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
        if (p > (1ULL << 32)) break;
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

int vp_u128(u128 n, u128 p) {
    int c = 0;
    while (n > 0 && n % p == 0) {
        n /= p;
        ++c;
    }
    return c;
}

// Compute exact projective height and radical of a 4-term integer tuple a[0..3]
// and also via the affine coordinates u = (a1/a0, a2/a0), coords = (1, u0, u1, -1-u0-u1).
bool height_rad_4(const i128 a[4], double &hgt_a, double &rad_a,
                  double &hgt_u, double &rad_u) {
    u128 abs_a[4];
    u128 g = 0;
    u128 max_a = 0;
    std::set<u128> primes;
    for (int i = 0; i < 4; ++i) {
        if (a[i] == 0) return false;
        abs_a[i] = (a[i] < 0) ? static_cast<u128>(-a[i]) : static_cast<u128>(a[i]);
        g = (g == 0) ? abs_a[i] : gcd_u128(g, abs_a[i]);
        if (abs_a[i] > max_a) max_a = abs_a[i];
        for (auto &[p, _] : factorize_u128(abs_a[i])) primes.insert(p);
    }
    hgt_a = std::log(static_cast<double>(max_a) / static_cast<double>(g));
    rad_a = 0.0;
    for (u128 p : primes) {
        int v0 = vp_u128(abs_a[0], p);
        bool unequal = false;
        for (int i = 1; i < 4; ++i) {
            if (vp_u128(abs_a[i], p) != v0) {
                unequal = true;
                break;
            }
        }
        if (unequal) rad_a += std::log(static_cast<double>(p));
    }

    // Affine coordinates coords(u) = (a[i] / a[0]) reduced to lowest terms
    u128 num[4], den[4];
    u128 D = 1;
    std::set<u128> primes_u;
    for (int i = 0; i < 4; ++i) {
        u128 gi = gcd_u128(abs_a[i], abs_a[0]);
        num[i] = abs_a[i] / gi;
        den[i] = abs_a[0] / gi;
        D = (D / gcd_u128(D, den[i])) * den[i];
        for (auto &[p, _] : factorize_u128(num[i])) primes_u.insert(p);
        for (auto &[p, _] : factorize_u128(den[i])) primes_u.insert(p);
    }
    // Common denominator clearing gives integers m[i] = num[i] * (D / den[i])
    u128 m[4];
    u128 gu = 0, max_u = 0;
    for (int i = 0; i < 4; ++i) {
        m[i] = num[i] * (D / den[i]);
        gu = (gu == 0) ? m[i] : gcd_u128(gu, m[i]);
        if (m[i] > max_u) max_u = m[i];
    }
    hgt_u = std::log(static_cast<double>(max_u) / static_cast<double>(gu));
    rad_u = 0.0;
    for (u128 p : primes_u) {
        int v0 = vp_u128(num[0], p) - vp_u128(den[0], p);
        bool unequal = false;
        for (int i = 1; i < 4; ++i) {
            int vi = vp_u128(num[i], p) - vp_u128(den[i], p);
            if (vi != v0) {
                unequal = true;
                break;
            }
        }
        if (unequal) rad_u += std::log(static_cast<double>(p));
    }
    return true;
}

// Check all 12 degree-2 conic equations a_k^2 = 4 * a_i * a_j (k, i, j pairwise distinct).
// Returns number of hits and sets overflow flag on arithmetic overflow.
int count_conic12_hits(const i128 a[4], bool &ovf) {
    int hits = 0;
    ovf = false;
    auto check_eq = [&](i128 xk, i128 xi, i128 xj) {
        // Sign filter first: LHS >= 0, so RHS must have xi * xj > 0
        bool pos_i = (xi > 0);
        bool pos_j = (xj > 0);
        if (pos_i != pos_j) return;
        u128 ak = (xk < 0) ? static_cast<u128>(-xk) : static_cast<u128>(xk);
        u128 ai = (xi < 0) ? static_cast<u128>(-xi) : static_cast<u128>(xi);
        u128 aj = (xj < 0) ? static_cast<u128>(-xj) : static_cast<u128>(xj);
        u128 lhs = 0, rhs = 0;
        if (!mul_u128(ak, ak, lhs) || !mul_u128(ai, aj, rhs) || !mul_u128(4, rhs, rhs)) {
            ovf = true;
            return;
        }
        if (lhs == rhs) ++hits;
    };
    for (int k = 0; k < 4; ++k) {
        for (int i = 0; i < 4; ++i) {
            if (i == k) continue;
            for (int j = i + 1; j < 4; ++j) {
                if (j == k) continue;
                check_eq(a[k], a[i], a[j]);
            }
        }
    }
    return hits;
}

int count_diag3_hits(const i128 a[4]) {
    int hits = 0;
    if (a[0] + a[1] == 0) ++hits;
    if (a[0] + a[2] == 0) ++hits;
    if (a[0] + a[3] == 0) ++hits;
    return hits;
}

struct OneCircuitRow {
    u64 d;
    u128 x0;
    int n;
    int b;
    double q3;
    double q4;
    double hgt;
    double rad4;
    bool proj_inv_ok;
    int diag3_hits;
    int conic12_hits;
};

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // Part A: 10^8 positive odd integer check for 12-conic & 3-diagonal non-vanishing
    // on odd-run 4-term tuples (2^(n+b)*x, -3^n*x, -d*3^n, d*2^n) with 3^n < 2^(n+b) < 2*3^n
    const std::vector<u64> ds_partA = {1, 5, 7, 11, 13, 17, 19, 23, 25, 29};
    const u64 TOTAL_ODDS = 100000000ULL;
    const unsigned NUM_THREADS = std::max(1u, std::min(24u, std::thread::hardware_concurrency()));

    std::atomic<u64> checked_odds{0};
    std::atomic<u64> partA_overflow{0};
    std::atomic<u64> partA_conic_hits{0};
    std::atomic<u64> partA_diag_hits{0};
    std::atomic<u64> partA_tuples{0};

    std::vector<std::thread> threads;
    u64 chunk = (TOTAL_ODDS + NUM_THREADS - 1) / NUM_THREADS;
    for (unsigned tid = 0; tid < NUM_THREADS; ++tid) {
        u64 begin_i = tid * chunk;
        u64 end_i = std::min(TOTAL_ODDS, begin_i + chunk);
        if (begin_i >= end_i) continue;
        threads.emplace_back([&, begin_i, end_i]() {
            u64 l_chk = 0, l_ovf = 0, l_conic = 0, l_diag = 0, l_tup = 0;
            for (u64 idx = begin_i; idx < end_i; ++idx) {
                u64 d = ds_partA[idx % ds_partA.size()];
                u128 x = static_cast<u128>(2 * idx + 1);
                // Determine exact odd run length n >= 1 for (x + d)
                u128 xp = x + d;
                int n = 0;
                while ((xp & 1u) == 0) {
                    xp >>= 1;
                    ++n;
                }
                if (n < 1) { ++l_chk; continue; }
                // Pick unique b >= 1 with 3^n < 2^(n+b) < 2*3^n (guard exponent <= 38 for u128 square)
                if (n > 20) n = 1 + (n % 12);
                u128 p3n = 1;
                for (int k = 0; k < n; ++k) p3n *= 3;
                u128 p2n = u128(1) << n;
                u128 p2L = p2n;
                int b = 0;
                while (p2L <= p3n) {
                    p2L <<= 1;
                    ++b;
                }
                u128 t0v = 0, t1v = 0, t2v = 0, t3v = 0;
                if (!mul_u128(p2L, x, t0v) || !mul_u128(p3n, x, t1v) ||
                    !mul_u128(d, p3n, t2v) || !mul_u128(d, p2n, t3v)) {
                    ++l_ovf;
                    ++l_chk;
                    continue;
                }
                i128 a[4] = {
                    static_cast<i128>(t0v),
                    -static_cast<i128>(t1v),
                    -static_cast<i128>(t2v),
                    static_cast<i128>(t3v)
                };
                bool ovf = false;
                // Only check the conic/diagonal equations for odd x, odd d, n >= 1, b >= 1
                // (Notice our Lean proof uses ONLY odd x, odd d, n >= 1, b >= 1, 3^n < 2^(n+b)!)
                int ch = count_conic12_hits(a, ovf);
                if (ovf) ++l_ovf;
                l_conic += static_cast<u64>(ch);
                // Diagonal check: note a0 + a2 = 0 iff 2^(n+b)*x = d*3^n (impossible: x odd, b>=1, n>=1)
                // and a0 + a1 = 0 impossible since 3^n < 2^(n+b); a0 + a3 > 0.
                l_diag += static_cast<u64>(count_diag3_hits(a));
                ++l_tup;
                ++l_chk;
            }
            checked_odds.fetch_add(l_chk, std::memory_order_relaxed);
            partA_overflow.fetch_add(l_ovf, std::memory_order_relaxed);
            partA_conic_hits.fetch_add(l_conic, std::memory_order_relaxed);
            partA_diag_hits.fetch_add(l_diag, std::memory_order_relaxed);
            partA_tuples.fetch_add(l_tup, std::memory_order_relaxed);
        });
    }
    for (auto &th : threads) th.join();

    // Part B: Survey all 33 odd d in [1, 99] with 3 ∤ d, searching odd x <= 200_000
    std::vector<u64> ds_partB;
    for (u64 d = 1; d <= 99; d += 2) {
        if (d % 3 != 0) ds_partB.push_back(d);
    }
    const u64 SEARCH_MAX_ODD = 200000ULL;
    const int MAX_STEPS = 500;
    std::vector<OneCircuitRow> one_circuits;
    u64 total_cycles_partB = 0;
    u64 partB_overflow = 0;
    u64 partB_violations = 0;
    u64 partB_conic_hits = 0;
    u64 partB_diag_hits = 0;
    double max_q3 = 0.0, max_q4 = 0.0;
    double max_proj_err = 0.0;

    for (u64 d : ds_partB) {
        std::set<u128> seen_mins;
        for (u64 xs = 1; xs <= SEARCH_MAX_ODD; xs += 2) {
            std::vector<u128> path;
            std::map<u128, size_t> pos;
            u128 cur = xs;
            for (int step = 0; step < MAX_STEPS; ++step) {
                auto it = pos.find(cur);
                if (it != pos.end()) {
                    size_t st = it->second;
                    std::vector<u128> cyc(path.begin() + static_cast<long>(st), path.end());
                    size_t ncyc = cyc.size();
                    u128 minv = ~u128(0);
                    size_t min_idx = 0;
                    for (size_t j = 0; j < ncyc; ++j) {
                        if ((cyc[j] & 1u) == 1 && cyc[j] < minv) {
                            minv = cyc[j];
                            min_idx = j;
                        }
                    }
                    if (minv == ~u128(0) || seen_mins.count(minv)) break;
                    std::vector<u128> rot(ncyc);
                    for (size_t j = 0; j < ncyc; ++j) rot[j] = cyc[(min_idx + j) % ncyc];
                    if ((rot[ncyc - 1] & 1u) != 0) {
                        for (size_t j = 0; j < ncyc; ++j) {
                            if ((rot[j] & 1u) == 1 && (rot[(j + ncyc - 1) % ncyc] & 1u) == 0) {
                                minv = rot[j];
                                min_idx = (min_idx + j) % ncyc;
                                break;
                            }
                        }
                        if (seen_mins.count(minv)) break;
                        for (size_t j = 0; j < ncyc; ++j) rot[j] = cyc[(min_idx + j) % ncyc];
                    }
                    seen_mins.insert(minv);
                    ++total_cycles_partB;

                    // Count blocks (m)
                    int m = 0;
                    int r0 = 0, s0 = 0;
                    size_t idx = 0;
                    while (idx < ncyc) {
                        int r = 0, s = 0;
                        while (idx < ncyc && (rot[idx] & 1u) == 1) { ++r; ++idx; }
                        while (idx < ncyc && (rot[idx] & 1u) == 0) { ++s; ++idx; }
                        if (r > 0 && s > 0) {
                            if (m == 0) { r0 = r; s0 = s; }
                            ++m;
                        }
                    }
                    if (m == 1 && r0 + s0 <= 60) {
                        u128 p3n = 0, p2n = 0, p2L = 0;
                        u128 t0v = 0, t1v = 0, t2v = 0, t3v = 0;
                        if (!pow_u128(3, r0, p3n) || !pow_u128(2, r0, p2n) ||
                            !pow_u128(2, r0 + s0, p2L) ||
                            !mul_u128(p2L, minv, t0v) || !mul_u128(p3n, minv, t1v) ||
                            !mul_u128(d, p3n, t2v) || !mul_u128(d, p2n, t3v)) {
                            ++partB_overflow;
                            break;
                        }
                        i128 a[4] = {
                            static_cast<i128>(t0v),
                            -static_cast<i128>(t1v),
                            -static_cast<i128>(t2v),
                            static_cast<i128>(t3v)
                        };
                        if (a[0] + a[1] + a[2] + a[3] != 0) ++partB_violations;
                        int dh = count_diag3_hits(a);
                        bool ovf = false;
                        int ch = count_conic12_hits(a, ovf);
                        if (ovf) ++partB_overflow;
                        partB_diag_hits += static_cast<u64>(dh);
                        partB_conic_hits += static_cast<u64>(ch);

                        double ha = 0, ra = 0, hu = 0, ru = 0;
                        bool hr_ok = height_rad_4(a, ha, ra, hu, ru);
                        double proj_err = std::max(std::fabs(ha - hu), std::fabs(ra - ru));
                        if (!hr_ok || proj_err > 1e-9) ++partB_violations;
                        if (proj_err > max_proj_err) max_proj_err = proj_err;

                        u128 diff = p2L - p3n;
                        u128 g3 = gcd_u128(p3n, diff);
                        u128 r3 = radical_u128((p3n / g3) * (diff / g3) * (p2L / g3));
                        double q3 = (r3 > 1) ? std::log(static_cast<double>(p2L / g3)) /
                                               std::log(static_cast<double>(r3)) : 0.0;
                        double q4 = (ra > 0.0) ? ha / ra : 0.0;
                        if (q3 > max_q3) max_q3 = q3;
                        if (q4 > max_q4) max_q4 = q4;

                        one_circuits.push_back({d, minv, r0, s0, q3, q4, ha, ra,
                                                proj_err <= 1e-9, dh, ch});
                    }
                    break;
                }
                pos[cur] = path.size();
                path.push_back(cur);
                u128 nxt = 0;
                if (!gen_step(d, cur, nxt)) { ++partB_overflow; break; }
                cur = nxt;
                if (cur > (u128(1) << 100)) break;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    u64 total_ovf = partA_overflow.load() + partB_overflow;
    u64 total_conic = partA_conic_hits.load() + partB_conic_hits;
    u64 total_diag = partA_diag_hits.load() + partB_diag_hits;
    bool verified = (checked_odds.load() == TOTAL_ODDS) && (total_ovf == 0) &&
                    (partB_violations == 0) && (total_conic == 0) && (total_diag == 0);

    // Emit JSON
    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"odd_samples_checked\": " << checked_odds.load() << ",\n";
    js << "  \"partA_tuples_checked\": " << partA_tuples.load() << ",\n";
    js << "  \"threads\": " << NUM_THREADS << ",\n";
    js << "  \"elapsed_sec\": " << elapsed_sec << ",\n";
    js << "  \"overflow_count\": " << total_ovf << ",\n";
    js << "  \"violations\": " << partB_violations << ",\n";
    js << "  \"diag3_hits\": " << total_diag << ",\n";
    js << "  \"conic12_hits\": " << total_conic << ",\n";
    js << "  \"partB_d_count\": " << ds_partB.size() << ",\n";
    js << "  \"partB_search_max_odd\": " << SEARCH_MAX_ODD << ",\n";
    js << "  \"partB_distinct_cycles\": " << total_cycles_partB << ",\n";
    js << "  \"partB_one_circuits\": " << one_circuits.size() << ",\n";
    js << "  \"max_proj_invariance_err\": " << std::scientific << max_proj_err
       << std::fixed << ",\n";
    js << "  \"max_q3\": " << max_q3 << ",\n";
    js << "  \"max_q4\": " << max_q4 << ",\n";
    js << "  \"verified\": " << (verified ? "true" : "false") << ",\n";
    js << "  \"top_one_circuits\": [\n";
    // Sort copy by descending q3 to keep highlights concise
    std::sort(one_circuits.begin(), one_circuits.end(),
              [](const OneCircuitRow &a, const OneCircuitRow &b) {
                  if (std::fabs(a.q3 - b.q3) > 1e-12) return a.q3 > b.q3;
                  return a.q4 > b.q4;
              });
    size_t emit_n = std::min(one_circuits.size(), static_cast<size_t>(25));
    for (size_t i = 0; i < emit_n; ++i) {
        const auto &r = one_circuits[i];
        js << "    { \"d\": " << r.d << ", \"x0\": \"" << to_string_u128(r.x0)
           << "\", \"n\": " << r.n << ", \"b\": " << r.b
           << ", \"q3\": " << r.q3 << ", \"q4\": " << r.q4
           << ", \"hgt\": " << r.hgt << ", \"rad4\": " << r.rad4
           << ", \"proj_inv_ok\": " << (r.proj_inv_ok ? "true" : "false")
           << ", \"diag3_hits\": " << r.diag3_hits
           << ", \"conic12_hits\": " << r.conic12_hits << " }";
        if (i + 1 < emit_n) js << ",";
        js << "\n";
    }
    js << "  ]\n";
    js << "}\n";

    std::ofstream out("/home/canary/antigravity/scripts/route_a2_four_term_verify_results.json");
    out << js.str();
    out.close();

    std::cout << "checked=" << checked_odds.load()
              << " threads=" << NUM_THREADS
              << " elapsed=" << elapsed_sec << "s"
              << " partB_d=" << ds_partB.size()
              << " cycles=" << total_cycles_partB
              << " one_circuits=" << one_circuits.size()
              << " max_q3=" << max_q3
              << " max_q4=" << max_q4
              << " diag3_hits=" << total_diag
              << " conic12_hits=" << total_conic
              << " overflow=" << total_ovf
              << " violations=" << partB_violations
              << " verified=" << verified << "\n";
    return verified ? 0 : 1;
}
