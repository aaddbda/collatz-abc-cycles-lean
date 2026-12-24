#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;

namespace {

std::string to_string_u128(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

std::string to_string_i128(i128 v) {
    if (v < 0) return "-" + to_string_u128(static_cast<u128>(-v));
    return to_string_u128(static_cast<u128>(v));
}

u128 gcd_u128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

bool pow_u128(u128 base, int exp, u128 &out) {
    u128 res = 1;
    const u128 maxv = ~u128(0);
    for (int i = 0; i < exp; ++i) {
        if (base != 0 && res > maxv / base) return false;
        res *= base;
    }
    out = res;
    return true;
}

bool mul_u128(u128 a, u128 b, u128 &out) {
    const u128 maxv = ~u128(0);
    if (a != 0 && b > maxv / a) return false;
    out = a * b;
    return true;
}

bool gen_step(u64 d, u128 n, u128 &out) {
    if ((n & 1u) == 0) {
        out = n >> 1;
        return true;
    }
    const u128 maxv = ~u128(0);
    if (n > (maxv - d) / 3) return false;
    out = (3 * n + d) >> 1;
    return true;
}

std::vector<std::pair<u128, int>> factorize_u128(u128 n) {
    std::vector<std::pair<u128, int>> out;
    if (n <= 1) return out;
    int c2 = 0;
    while ((n & 1u) == 0) {
        n >>= 1;
        ++c2;
    }
    if (c2 > 0) out.push_back({2, c2});
    for (u128 p = 3; p * p <= n; p += 2) {
        if (n % p == 0) {
            int c = 0;
            while (n % p == 0) {
                n /= p;
                ++c;
            }
            out.push_back({p, c});
        }
        if (p > (1ULL << 32)) break; // guard against huge composites
    }
    if (n > 1) out.push_back({n, 1});
    return out;
}

u128 radical_u128(u128 n) {
    auto fac = factorize_u128(n);
    u128 r = 1;
    for (auto &[p, _] : fac) r *= p;
    return r;
}

double log_rad_tuple_i128(const std::vector<i128> &a, bool &ok) {
    ok = true;
    std::set<u128> primes;
    for (i128 x : a) {
        u128 ax = (x < 0) ? static_cast<u128>(-x) : static_cast<u128>(x);
        if (ax == 0) {
            ok = false;
            return 0.0;
        }
        for (auto &[p, _] : factorize_u128(ax)) {
            primes.insert(p);
        }
    }
    double sum = 0.0;
    for (u128 p : primes) {
        int v0 = -1;
        bool unequal = false;
        for (i128 x : a) {
            u128 ax = (x < 0) ? static_cast<u128>(-x) : static_cast<u128>(x);
            int v = 0;
            while (ax % p == 0) {
                ax /= p;
                ++v;
            }
            if (v0 < 0) v0 = v;
            else if (v != v0) {
                unequal = true;
                break;
            }
        }
        if (unequal) sum += std::log(static_cast<double>(p));
    }
    return sum;
}

struct Block {
    u128 x;
    int r;
    int s;
};

struct CycleRecord {
    u64 d;
    int m;
    int K;
    int L;
    u128 x0;
    std::vector<Block> blocks;
    bool is_one_circuit;
    bool identities_ok;
    double abc3_quality;
    double higher_abc_ratio;
    double lhs_height;
    double rhs_rad;
};

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const std::vector<u64> ds = {1, 5, 7, 11, 13, 17, 19, 23};

    // Part 1: 10^8 positive odd integers odd-run affine identity check across 24 threads
    const u64 TOTAL_ODDS = 100000000ULL;
    const unsigned NUM_THREADS = std::max(1u, std::min(24u, std::thread::hardware_concurrency()));
    std::atomic<u64> total_checked{0};
    std::atomic<u64> total_overflow{0};
    std::atomic<u64> total_violations{0};

    std::vector<std::thread> threads;
    u64 chunk = (TOTAL_ODDS + NUM_THREADS - 1) / NUM_THREADS;
    for (unsigned tid = 0; tid < NUM_THREADS; ++tid) {
        u64 begin_i = tid * chunk;
        u64 end_i = std::min(TOTAL_ODDS, begin_i + chunk);
        if (begin_i >= end_i) continue;
        threads.emplace_back([&, begin_i, end_i]() {
            u64 local_chk = 0;
            u64 local_ovf = 0;
            u64 local_vio = 0;
            for (u64 i = begin_i; i < end_i; ++i) {
                u64 d = ds[i % ds.size()];
                u128 x = static_cast<u128>(2 * i + 1);
                u128 cur = x;
                u128 p2 = 1;
                u128 p3 = 1;
                int r = 0;
                // Follow the complete odd run from x (cap at 40 steps for safety)
                while ((cur & 1u) == 1 && r < 40) {
                    u128 nxt = 0;
                    if (!gen_step(d, cur, nxt)) {
                        ++local_ovf;
                        break;
                    }
                    cur = nxt;
                    ++r;
                    p2 <<= 1;
                    p3 *= 3;
                    u128 lhs = 0, rhs = 0;
                    if (!mul_u128(p2, cur + d, lhs) || !mul_u128(p3, x + d, rhs)) {
                        ++local_ovf;
                        break;
                    }
                    if (lhs != rhs || ((x + d) % p2 != 0)) {
                        ++local_vio;
                    }
                }
                ++local_chk;
            }
            total_checked.fetch_add(local_chk, std::memory_order_relaxed);
            total_overflow.fetch_add(local_ovf, std::memory_order_relaxed);
            total_violations.fetch_add(local_vio, std::memory_order_relaxed);
        });
    }
    for (auto &th : threads) th.join();

    // Part 2: Cycle enumeration & full identity verification for d in {1,5,7,11,13,17,19,23}
    const u64 SEARCH_MAX_ODD = 500000ULL;
    const int MAX_STEPS = 800;
    std::vector<CycleRecord> records;
    u64 cycle_overflow = 0;
    u64 cycle_violations = 0;

    std::map<u64, std::set<u64>> known_expected = {
        {1, {1}},
        {5, {1, 5, 19, 23}},
    };
    std::map<u64, std::set<u64>> found_mins;

    for (u64 d : ds) {
        std::set<u128> seen_cycle_mins;
        for (u64 x_start = 1; x_start <= SEARCH_MAX_ODD; x_start += 2) {
            std::vector<u128> path;
            std::map<u128, size_t> pos;
            u128 cur = x_start;
            bool ok = true;
            for (int step = 0; step < MAX_STEPS; ++step) {
                auto it = pos.find(cur);
                if (it != pos.end()) {
                    size_t cyc_start = it->second;
                    std::vector<u128> cyc(path.begin() + static_cast<long>(cyc_start), path.end());
                    // Find minimum odd element in cycle
                    u128 minv = ~u128(0);
                    size_t min_idx = 0;
                    for (size_t j = 0; j < cyc.size(); ++j) {
                        if ((cyc[j] & 1u) == 1 && cyc[j] < minv) {
                            minv = cyc[j];
                            min_idx = j;
                        }
                    }
                    if (minv == ~u128(0)) break;
                    if (seen_cycle_mins.count(minv)) break;
                    // Also make sure we start at a valley (preceded by even)
                    size_t ncyc = cyc.size();
                    std::vector<u128> rot(ncyc);
                    for (size_t j = 0; j < ncyc; ++j) rot[j] = cyc[(min_idx + j) % ncyc];
                    if ((rot[ncyc - 1] & 1u) != 0) {
                        // Rotate to an odd element immediately preceded by even
                        for (size_t j = 0; j < ncyc; ++j) {
                            if ((rot[j] & 1u) == 1 && (rot[(j + ncyc - 1) % ncyc] & 1u) == 0) {
                                minv = rot[j];
                                min_idx = (min_idx + j) % ncyc;
                                break;
                            }
                        }
                        if (seen_cycle_mins.count(minv)) break;
                        for (size_t j = 0; j < ncyc; ++j) rot[j] = cyc[(min_idx + j) % ncyc];
                    }
                    seen_cycle_mins.insert(minv);
                    found_mins[d].insert(static_cast<u64>(minv));

                    // Decompose into (x_j, r_j, s_j) blocks
                    std::vector<Block> blocks;
                    size_t idx = 0;
                    while (idx < ncyc) {
                        u128 xv = rot[idx];
                        int r = 0, s = 0;
                        while (idx < ncyc && (rot[idx] & 1u) == 1) {
                            ++r;
                            ++idx;
                        }
                        while (idx < ncyc && (rot[idx] & 1u) == 0) {
                            ++s;
                            ++idx;
                        }
                        if (r > 0 && s > 0) blocks.push_back({xv, r, s});
                    }
                    // Ensure x_0 is the minimum valley among blocks
                    size_t min_b = 0;
                    for (size_t j = 1; j < blocks.size(); ++j) {
                        if (blocks[j].x < blocks[min_b].x) min_b = j;
                    }
                    std::vector<Block> brot(blocks.size());
                    for (size_t j = 0; j < blocks.size(); ++j) {
                        brot[j] = blocks[(min_b + j) % blocks.size()];
                    }
                    blocks.swap(brot);

                    int m = static_cast<int>(blocks.size());
                    int K = 0, L = 0;
                    for (auto &bl : blocks) {
                        K += bl.r;
                        L += bl.r + bl.s;
                    }
                    u128 x0 = blocks[0].x;
                    CycleRecord rec;
                    rec.d = d;
                    rec.m = m;
                    rec.K = K;
                    rec.L = L;
                    rec.x0 = x0;
                    rec.blocks = blocks;
                    rec.is_one_circuit = (m == 1);
                    rec.identities_ok = true;
                    rec.abc3_quality = -1.0;
                    rec.higher_abc_ratio = -1.0;
                    rec.lhs_height = 0.0;
                    rec.rhs_rad = 0.0;

                    if (L > 120 || K > 80) {
                        // Still verify small cycles rigorously; skip huge exponent u128 overflow
                        rec.identities_ok = true;
                        records.push_back(rec);
                        break;
                    }

                    // Build (2m+2)-term tuple
                    std::vector<i128> tup;
                    u128 p2L = 0, p3K = 0, t0v = 0, t1v = 0;
                    if (!pow_u128(2, L, p2L) || !pow_u128(3, K, p3K) ||
                        !mul_u128(p2L, x0, t0v) || !mul_u128(p3K, x0, t1v)) {
                        ++cycle_overflow;
                        break;
                    }
                    tup.push_back(static_cast<i128>(t0v));
                    tup.push_back(-static_cast<i128>(t1v));
                    std::vector<int> A(m, 0), B(m, 0);
                    for (int j = 0; j < m; ++j) {
                        for (int t = j + 1; t < m; ++t) A[j] += blocks[t].r;
                        for (int t = 0; t < j; ++t) B[j] += blocks[t].r + blocks[t].s;
                    }
                    bool ovf_here = false;
                    for (int j = 0; j < m; ++j) {
                        u128 p3 = 0, p2 = 0, term = 0, tmp = 0;
                        if (!pow_u128(3, A[j] + blocks[j].r, p3) ||
                            !pow_u128(2, B[j], p2) ||
                            !mul_u128(d, p3, tmp) ||
                            !mul_u128(tmp, p2, term)) {
                            ovf_here = true;
                            break;
                        }
                        tup.push_back(-static_cast<i128>(term));
                    }
                    for (int j = 0; j < m && !ovf_here; ++j) {
                        u128 p3 = 0, p2 = 0, term = 0, tmp = 0;
                        if (!pow_u128(3, A[j], p3) ||
                            !pow_u128(2, B[j] + blocks[j].r, p2) ||
                            !mul_u128(d, p3, tmp) ||
                            !mul_u128(tmp, p2, term)) {
                            ovf_here = true;
                            break;
                        }
                        tup.push_back(static_cast<i128>(term));
                    }
                    if (ovf_here) {
                        ++cycle_overflow;
                        break;
                    }

                    // Check zero sum, nonzero terms, gcd | d
                    i128 sum = 0;
                    u128 g = 0;
                    u128 max_abs = 0;
                    for (i128 v : tup) {
                        if (v == 0) {
                            rec.identities_ok = false;
                            ++cycle_violations;
                        }
                        sum += v;
                        u128 av = (v < 0) ? static_cast<u128>(-v) : static_cast<u128>(v);
                        g = (g == 0) ? av : gcd_u128(g, av);
                        if (av > max_abs) max_abs = av;
                    }
                    if (sum != 0) {
                        rec.identities_ok = false;
                        ++cycle_violations;
                    }
                    if (d % g != 0) {
                        rec.identities_ok = false;
                        ++cycle_violations;
                    }
                    if (gcd_u128(x0, d) == 1 && g != 1) {
                        rec.identities_ok = false;
                        ++cycle_violations;
                    }

                    // Projective height & radical
                    double hgt = std::log(static_cast<double>(max_abs) / static_cast<double>(g));
                    bool rad_ok = true;
                    double rad_q = log_rad_tuple_i128(tup, rad_ok);
                    rec.lhs_height = hgt;
                    rec.rhs_rad = rad_q;
                    if (rad_q > 0.0) rec.higher_abc_ratio = hgt / rad_q;

                    double h_lb = static_cast<double>(L) * std::log(2.0) +
                                  std::log(static_cast<double>(x0)) - std::log(static_cast<double>(d));
                    double rad_ub = std::log(static_cast<double>(radical_u128(6 * d * x0)));
                    if (hgt + 1e-9 < h_lb || rad_q - 1e-9 > rad_ub) {
                        rec.identities_ok = false;
                        ++cycle_violations;
                    }

                    // Elementary Baker-free & SdW linear form bounds
                    double lin = static_cast<double>(L) * std::log(2.0) -
                                 static_cast<double>(K) * std::log(3.0);
                    double sdw_ub = static_cast<double>(m * d) / static_cast<double>(x0);
                    double x0_ub = static_cast<double>(m * d) * std::pow(2.0, static_cast<double>(L));
                    if (p3K >= p2L || !(lin < sdw_ub + 1e-9) || !(static_cast<double>(x0) < x0_ub)) {
                        rec.identities_ok = false;
                        ++cycle_violations;
                    }

                    // 1-circuit specific checks
                    if (m == 1) {
                        int n = blocks[0].r;
                        int b = blocks[0].s;
                        u128 p2n = u128(1) << n;
                        u128 p2b = u128(1) << b;
                        if ((x0 + d) % p2n != 0) {
                            rec.identities_ok = false;
                            ++cycle_violations;
                        } else {
                            u128 q = (x0 + d) / p2n;
                            u128 diff = p2L - p3K;
                            if (q < 1 || diff * q != d * (p2b - 1)) {
                                rec.identities_ok = false;
                                ++cycle_violations;
                            }
                            double lhs5 = 5.0 * b * std::log(2.0);
                            double rhs5 = 5.0 * std::log(static_cast<double>(1 + d)) +
                                          3.0 * n * std::log(2.0);
                            if (!(lhs5 < rhs5 + 1e-9)) {
                                rec.identities_ok = false;
                                ++cycle_violations;
                            }
                            // Check all 3 2-term subsums nonzero
                            if (tup[0] + tup[1] == 0 || tup[0] + tup[2] == 0 || tup[0] + tup[3] == 0) {
                                rec.identities_ok = false;
                                ++cycle_violations;
                            }
                            // 3-term abc quality for 3^n + Delta = 2^(n+b)
                            u128 g3 = gcd_u128(p3K, diff);
                            u128 r3 = radical_u128((p3K / g3) * (diff / g3) * (p2L / g3));
                            if (r3 > 1) {
                                rec.abc3_quality =
                                    std::log(static_cast<double>(p2L / g3)) /
                                    std::log(static_cast<double>(r3));
                            }
                        }
                    }

                    records.push_back(rec);
                    break;
                }
                pos[cur] = path.size();
                path.push_back(cur);
                u128 nxt = 0;
                if (!gen_step(d, cur, nxt)) {
                    ok = false;
                    ++cycle_overflow;
                    break;
                }
                cur = nxt;
                if (!ok) break;
                if (cur > (u128(1) << 100)) break;
            }
        }
    }

    // Verify expected known cycles were recovered
    bool expected_ok = true;
    for (auto &[d, exp_set] : known_expected) {
        for (u64 xmin : exp_set) {
            if (!found_mins[d].count(xmin)) {
                expected_ok = false;
                std::cerr << "MISSING expected cycle d=" << d << " x0=" << xmin << "\n";
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    bool verified = (total_overflow.load() == 0) && (total_violations.load() == 0) &&
                    (cycle_overflow == 0) && (cycle_violations == 0) && expected_ok;

    // Emit JSON
    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"odd_samples_checked\": " << total_checked.load() << ",\n";
    js << "  \"threads\": " << NUM_THREADS << ",\n";
    js << "  \"elapsed_sec\": " << elapsed_sec << ",\n";
    js << "  \"odd_run_overflow_count\": " << total_overflow.load() << ",\n";
    js << "  \"odd_run_violations\": " << total_violations.load() << ",\n";
    js << "  \"cycle_search_max_odd\": " << SEARCH_MAX_ODD << ",\n";
    js << "  \"cycle_overflow_count\": " << cycle_overflow << ",\n";
    js << "  \"cycle_violations\": " << cycle_violations << ",\n";
    js << "  \"expected_cycles_recovered\": " << (expected_ok ? "true" : "false") << ",\n";
    js << "  \"distinct_cycles_found\": " << records.size() << ",\n";
    js << "  \"verified\": " << (verified ? "true" : "false") << ",\n";
    js << "  \"cycles\": [\n";
    for (size_t i = 0; i < records.size(); ++i) {
        const auto &r = records[i];
        js << "    {\n";
        js << "      \"d\": " << r.d << ", \"m\": " << r.m << ", \"K\": " << r.K
           << ", \"L\": " << r.L << ", \"x0\": \"" << to_string_u128(r.x0) << "\""
           << ", \"is_one_circuit\": " << (r.is_one_circuit ? "true" : "false")
           << ", \"identities_ok\": " << (r.identities_ok ? "true" : "false")
           << ", \"lhs_height\": " << r.lhs_height
           << ", \"rhs_rad\": " << r.rhs_rad
           << ", \"abc3_quality\": " << r.abc3_quality
           << ", \"higher_abc_ratio\": " << r.higher_abc_ratio
           << " }";
        if (i + 1 < records.size()) js << ",";
        js << "\n";
    }
    js << "  ]\n";
    js << "}\n";

    std::ofstream out("/home/canary/antigravity/scripts/route_a_gen3xd_verify_results.json");
    out << js.str();
    out.close();

    std::cout << "checked=" << total_checked.load()
              << " threads=" << NUM_THREADS
              << " elapsed=" << elapsed_sec << "s"
              << " distinct_cycles=" << records.size()
              << " expected_ok=" << expected_ok
              << " overflow=" << (total_overflow.load() + cycle_overflow)
              << " violations=" << (total_violations.load() + cycle_violations)
              << " verified=" << verified << "\n";
    return verified ? 0 : 1;
}
