#include <hip/hip_runtime.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

struct u128_dev {
    uint64_t lo;
    uint64_t hi;
};

__host__ __device__ static inline u128_dev u128_from(uint64_t x) {
    return {x, 0ULL};
}

__host__ __device__ static inline bool u128_is_odd(u128_dev x) {
    return (x.lo & 1ULL) != 0ULL;
}

__host__ __device__ static inline bool u128_eq(u128_dev a, u128_dev b) {
    return a.lo == b.lo && a.hi == b.hi;
}

__host__ __device__ static inline bool u128_lt(u128_dev a, u128_dev b) {
    return (a.hi < b.hi) || (a.hi == b.hi && a.lo < b.lo);
}

__host__ __device__ static inline u128_dev u128_shr1(u128_dev x) {
    return {(x.lo >> 1) | (x.hi << 63), x.hi >> 1};
}

__device__ static inline bool qx_step_dev(uint64_t q, uint64_t d, u128_dev &x) {
    if (!u128_is_odd(x)) {
        x = u128_shr1(x);
        return true;
    }
    // Multiply x by small odd q (3 or 5) and add d, checking 128-bit overflow exactly.
    uint64_t lo_mul = x.lo * q;
    uint64_t lo_hi = __umul64hi(x.lo, q);
    uint64_t hi_mul = x.hi * q;
    uint64_t hi_ov = __umul64hi(x.hi, q);
    if (hi_ov != 0ULL) return false;
    uint64_t hi1 = hi_mul + lo_hi;
    if (hi1 < hi_mul) return false;
    uint64_t lo2 = lo_mul + d;
    uint64_t carry = (lo2 < lo_mul) ? 1ULL : 0ULL;
    uint64_t hi2 = hi1 + carry;
    if (hi2 < hi1) return false;
    // Exact (q * x + d) / 2 since q * x + d is even.
    x = {(lo2 >> 1) | (hi2 << 63), hi2 >> 1};
    return true;
}

struct HitRecord {
    uint64_t x0;
    uint64_t x1;
    uint32_t kind; // 1 = 1-circuit, 2 = 2-cycle
    uint32_t k0;
    uint32_t b0;
    uint32_t k1;
    uint32_t b1;
    uint32_t pad;
};

static constexpr uint32_t MAX_HITS = 4096;
static constexpr uint32_t MAX_OVF = 1000000;

__global__ void scan_qx_kernel(
    uint64_t q,
    uint64_t d,
    uint64_t idx_offset,
    uint64_t count,
    HitRecord *hits,
    uint32_t *hit_count,
    uint64_t *ovf_buf,
    uint64_t *ovf_count)
{
    uint64_t tid = static_cast<uint64_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    uint64_t stride = static_cast<uint64_t>(gridDim.x) * blockDim.x;
    for (uint64_t i = tid; i < count; i += stride) {
        uint64_t x0_u64 = 2ULL * (idx_offset + i) + 1ULL;
        u128_dev x0 = u128_from(x0_u64);
        u128_dev cur = x0;
        uint32_t k0 = 0, b0 = 0;
        bool ok = true;

        // Block 0: odd run
        while (u128_is_odd(cur)) {
            if (k0 >= 256 || !qx_step_dev(q, d, cur)) { ok = false; break; }
            ++k0;
        }
        if (!ok) {
            uint64_t pos = atomicAdd(reinterpret_cast<unsigned long long *>(ovf_count), 1ULL);
            if (pos < MAX_OVF) ovf_buf[pos] = x0_u64;
            continue;
        }
        // Block 0: even run
        while (!u128_is_odd(cur)) {
            cur = u128_shr1(cur);
            ++b0;
        }
        if (u128_eq(cur, x0)) {
            uint32_t pos = atomicAdd(hit_count, 1u);
            if (pos < MAX_HITS) {
                hits[pos] = {x0_u64, x0_u64, 1u, k0, b0, 0u, 0u, 0u};
            }
            continue;
        }
        // If x1 < x0, x0 is not the minimum valley of any 2-cycle.
        if (u128_lt(cur, x0)) continue;

        u128_dev x1 = cur;
        uint32_t k1 = 0, b1 = 0;
        // Block 1: odd run
        while (u128_is_odd(cur)) {
            if (k1 >= 256 || !qx_step_dev(q, d, cur)) { ok = false; break; }
            ++k1;
        }
        if (!ok) {
            uint64_t pos = atomicAdd(reinterpret_cast<unsigned long long *>(ovf_count), 1ULL);
            if (pos < MAX_OVF) ovf_buf[pos] = x0_u64;
            continue;
        }
        // Block 1: even run
        while (!u128_is_odd(cur)) {
            cur = u128_shr1(cur);
            ++b1;
        }
        if (u128_eq(cur, x0)) {
            uint32_t pos = atomicAdd(hit_count, 1u);
            if (pos < MAX_HITS) {
                if (x1.hi != 0ULL) {
                    atomicAdd(reinterpret_cast<unsigned long long *>(ovf_count), 1ULL);
                } else {
                    hits[pos] = {x0_u64, x1.lo, 2u, k0, b0, k1, b1, 0u};
                }
            }
        }
    }
}

using u128_h = unsigned __int128;

static inline bool qx_step_host(uint64_t q, uint64_t d, u128_h &x) {
    if ((x & 1) == 0) {
        x >>= 1;
        return true;
    }
    if (x > (static_cast<u128_h>(-1) - d) / q) return false;
    x = (q * x + d) >> 1;
    return true;
}

static void cpu_crosscheck_map(uint64_t q, uint64_t d, uint64_t n_odd,
                               std::atomic<uint64_t> &c1, std::atomic<uint64_t> &c2,
                               std::atomic<uint64_t> &ovf) {
    unsigned nt = std::max(1u, std::min(24u, std::thread::hardware_concurrency()));
    uint64_t chunk = (n_odd + nt - 1) / nt;
    std::vector<std::thread> ts;
    for (unsigned t = 0; t < nt; ++t) {
        uint64_t s = t * chunk;
        if (s >= n_odd) break;
        uint64_t e = std::min(n_odd, s + chunk);
        ts.emplace_back([&, s, e]() {
            uint64_t lc1 = 0, lc2 = 0, lo = 0;
            for (uint64_t i = s; i < e; ++i) {
                uint64_t x0 = 2ULL * i + 1ULL;
                u128_h cur = x0;
                bool ok = true;
                int k0 = 0;
                while (cur & 1) {
                    if (k0++ >= 256 || !qx_step_host(q, d, cur)) { ok = false; break; }
                }
                if (!ok) { ++lo; continue; }
                while ((cur & 1) == 0) cur >>= 1;
                if (cur == x0) { ++lc1; continue; }
                if (cur < x0) continue;
                int k1 = 0;
                while (cur & 1) {
                    if (k1++ >= 256 || !qx_step_host(q, d, cur)) { ok = false; break; }
                }
                if (!ok) { ++lo; continue; }
                while ((cur & 1) == 0) cur >>= 1;
                if (cur == x0) ++lc2;
            }
            c1 += lc1;
            c2 += lc2;
            ovf += lo;
        });
    }
    for (auto &th : ts) th.join();
}

static void hip_check(hipError_t err, const char *msg) {
    if (err != hipSuccess) {
        std::cerr << "HIP error at " << msg << ": " << hipGetErrorString(err) << "\n";
        std::exit(2);
    }
}

struct MapResult {
    std::string name;
    uint64_t q;
    uint64_t d;
    uint64_t odd_scanned;
    double elapsed_sec;
    uint32_t hit_count;
    uint64_t overflow_count;
    std::vector<HitRecord> hits;
    std::vector<uint64_t> overflows;
    uint64_t cpu_c1;
    uint64_t cpu_c2;
    uint64_t cpu_ovf;
};

int main() {
    constexpr uint64_t MAX_X = 10000000000ULL;
    constexpr uint64_t TOTAL_ODD_PER_MAP = MAX_X / 2; // 5,000,000,000 odd ints in [1, 10^10]
    constexpr uint64_t CHUNK_ODD = 250000000ULL;      // 20 chunks per map
    constexpr uint64_t CPU_CHECK_ODD = 5000000ULL;    // x0 <= 10^7

    hipDeviceProp_t prop{};
    hip_check(hipGetDeviceProperties(&prop, 0), "getDeviceProperties");
    std::cout << "GPU: " << prop.name << " (" << prop.gcnArchName << ")\n";

    HitRecord *d_hits = nullptr;
    uint32_t *d_hit_count = nullptr;
    uint64_t *d_ovf_buf = nullptr;
    uint64_t *d_ovf_count = nullptr;
    hip_check(hipMalloc(&d_hits, MAX_HITS * sizeof(HitRecord)), "malloc hits");
    hip_check(hipMalloc(&d_hit_count, sizeof(uint32_t)), "malloc hit_count");
    hip_check(hipMalloc(&d_ovf_buf, MAX_OVF * sizeof(uint64_t)), "malloc ovf_buf");
    hip_check(hipMalloc(&d_ovf_count, sizeof(uint64_t)), "malloc ovf_count");

    std::vector<std::tuple<std::string, uint64_t, uint64_t>> maps = {
        {"3x+1", 3, 1},
        {"3x+5", 3, 5},
        {"5x+1", 5, 1},
    };
    std::vector<MapResult> results;
    auto t_all0 = std::chrono::steady_clock::now();

    for (const auto &entry : maps) {
        std::string name = std::get<0>(entry);
        uint64_t q = std::get<1>(entry);
        uint64_t d = std::get<2>(entry);
        hip_check(hipMemset(d_hit_count, 0, sizeof(uint32_t)), "memset hit_count");
        hip_check(hipMemset(d_ovf_count, 0, sizeof(uint64_t)), "memset ovf_count");

        auto t0 = std::chrono::steady_clock::now();
        int threads = 256;
        int blocks = 4096;
        for (uint64_t off = 0; off < TOTAL_ODD_PER_MAP; off += CHUNK_ODD) {
            uint64_t cnt = std::min(CHUNK_ODD, TOTAL_ODD_PER_MAP - off);
            hipLaunchKernelGGL(scan_qx_kernel, dim3(blocks), dim3(threads), 0, 0,
                               q, d, off, cnt, d_hits, d_hit_count, d_ovf_buf, d_ovf_count);
            hip_check(hipGetLastError(), "launch kernel");
        }
        hip_check(hipDeviceSynchronize(), "sync");
        auto t1 = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(t1 - t0).count();

        uint32_t h_hit_count = 0;
        uint64_t h_ovf_count = 0;
        hip_check(hipMemcpy(&h_hit_count, d_hit_count, sizeof(uint32_t), hipMemcpyDeviceToHost),
                  "cpy hit_count");
        hip_check(hipMemcpy(&h_ovf_count, d_ovf_count, sizeof(uint64_t), hipMemcpyDeviceToHost),
                  "cpy ovf_count");

        uint32_t n_copy_hits = std::min(h_hit_count, MAX_HITS);
        uint64_t n_copy_ovf = std::min(h_ovf_count, static_cast<uint64_t>(MAX_OVF));
        std::vector<HitRecord> hits(n_copy_hits);
        std::vector<uint64_t> ovfs(n_copy_ovf);
        if (n_copy_hits > 0) {
            hip_check(hipMemcpy(hits.data(), d_hits, n_copy_hits * sizeof(HitRecord),
                                hipMemcpyDeviceToHost), "cpy hits");
        }
        if (n_copy_ovf > 0) {
            hip_check(hipMemcpy(ovfs.data(), d_ovf_buf, n_copy_ovf * sizeof(uint64_t),
                                hipMemcpyDeviceToHost), "cpy ovfs");
        }
        std::sort(hits.begin(), hits.end(), [](const HitRecord &a, const HitRecord &b) {
            if (a.kind != b.kind) return a.kind < b.kind;
            return a.x0 < b.x0;
        });

        std::atomic<uint64_t> c1{0}, c2{0}, covf{0};
        cpu_crosscheck_map(q, d, CPU_CHECK_ODD, c1, c2, covf);

        std::cout << "[" << name << "] odd_scanned=" << TOTAL_ODD_PER_MAP
                  << " elapsed=" << std::fixed << std::setprecision(3) << elapsed << "s"
                  << " hits=" << h_hit_count
                  << " gpu_ovf=" << h_ovf_count
                  << " cpu_1e7=(c1:" << c1.load() << ",c2:" << c2.load()
                  << ",ovf:" << covf.load() << ")\n";
        for (const auto &hr : hits) {
            std::cout << "  hit kind=" << hr.kind << " x0=" << hr.x0
                      << " x1=" << hr.x1 << " k0=" << hr.k0 << " b0=" << hr.b0
                      << " k1=" << hr.k1 << " b1=" << hr.b1 << "\n";
        }
        results.push_back({name, q, d, TOTAL_ODD_PER_MAP, elapsed,
                           h_hit_count, h_ovf_count, hits, ovfs,
                           c1.load(), c2.load(), covf.load()});
    }

    auto t_all1 = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t_all1 - t_all0).count();

    hip_check(hipFree(d_hits), "free hits");
    hip_check(hipFree(d_hit_count), "free hit_count");
    hip_check(hipFree(d_ovf_buf), "free ovf_buf");
    hip_check(hipFree(d_ovf_count), "free ovf_count");

    uint64_t total_odd = 0;
    for (const auto &r : results) total_odd += r.odd_scanned;

    std::ofstream out("scripts/cond_abc_gpu_1e10_results.json");
    out << "{\n"
        << "  \"gpu_name\": \"" << prop.name << "\",\n"
        << "  \"gpu_arch\": \"" << prop.gcnArchName << "\",\n"
        << "  \"max_x\": " << MAX_X << ",\n"
        << "  \"total_odd_scanned\": " << total_odd << ",\n"
        << "  \"total_elapsed_sec\": " << std::fixed << std::setprecision(3) << total_sec << ",\n"
        << "  \"maps\": [\n";
    for (size_t mi = 0; mi < results.size(); ++mi) {
        const auto &r = results[mi];
        out << "    {\n"
            << "      \"name\": \"" << r.name << "\",\n"
            << "      \"q\": " << r.q << ",\n"
            << "      \"d\": " << r.d << ",\n"
            << "      \"odd_scanned\": " << r.odd_scanned << ",\n"
            << "      \"elapsed_sec\": " << std::fixed << std::setprecision(3) << r.elapsed_sec << ",\n"
            << "      \"hit_count\": " << r.hit_count << ",\n"
            << "      \"gpu_overflow_count\": " << r.overflow_count << ",\n"
            << "      \"cpu_1e7_c1\": " << r.cpu_c1 << ",\n"
            << "      \"cpu_1e7_c2\": " << r.cpu_c2 << ",\n"
            << "      \"cpu_1e7_ovf\": " << r.cpu_ovf << ",\n"
            << "      \"hits\": [";
        for (size_t i = 0; i < r.hits.size(); ++i) {
            const auto &h = r.hits[i];
            if (i) out << ", ";
            out << "{\"kind\": " << h.kind << ", \"x0\": " << h.x0
                << ", \"x1\": " << h.x1 << ", \"k0\": " << h.k0
                << ", \"b0\": " << h.b0 << ", \"k1\": " << h.k1
                << ", \"b1\": " << h.b1 << "}";
        }
        out << "],\n"
            << "      \"overflow_candidates_truncated\": "
            << (r.overflow_count > MAX_OVF ? "true" : "false") << ",\n"
            << "      \"overflow_candidates\": [";
        for (size_t i = 0; i < r.overflows.size(); ++i) {
            if (i) out << ", ";
            out << r.overflows[i];
        }
        out << "]\n"
            << "    }" << (mi + 1 < results.size() ? "," : "") << "\n";
    }
    out << "  ],\n"
        << "  \"post_verified\": false\n"
        << "}\n";
    out.close();
    std::cout << "Total odd scanned: " << total_odd << " in " << total_sec << "s\n";
    return 0;
}
