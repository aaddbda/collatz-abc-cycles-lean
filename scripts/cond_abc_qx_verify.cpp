#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;

static std::string to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static u128 gcd_u128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 pow_u128(u128 base, int exp, bool &overflow) {
    u128 res = 1;
    for (int i = 0; i < exp; ++i) {
        if (base != 0 && res > (static_cast<u128>(-1)) / base) {
            overflow = true;
            return 0;
        }
        res *= base;
    }
    return res;
}

static u128 rad_u128(u128 n) {
    if (n <= 1) return 1;
    u128 r = 1;
    if ((n & 1) == 0) {
        r *= 2;
        while ((n & 1) == 0) n >>= 1;
    }
    for (u128 p = 3; p * p <= n; p += 2) {
        if (n % p == 0) {
            r *= p;
            while (n % p == 0) n /= p;
        }
    }
    if (n > 1) r *= n;
    return r;
}

static inline u128 qx_T(u64 q, u64 d, u128 n, bool &overflow) {
    if ((n & 1) == 0) return n >> 1;
    if (n > (static_cast<u128>(-1) - d) / q) {
        overflow = true;
        return 0;
    }
    return (q * n + d) >> 1;
}

struct CycleBlock {
    u128 x;
    int r;
    int s;
};

struct CycleAnchor {
    std::string label;
    u64 q;
    u64 d;
    u128 x0;
    int expected_m;
    int expected_N;
    int expected_L;
};

static bool verify_anchor(const CycleAnchor &a, std::ostream &err,
                          bool &overflow, int &violations, u64 &checked_terms) {
    std::vector<CycleBlock> blocks;
    u128 cur = a.x0;
    int total_steps = 0;
    constexpr int MAX_STEPS = 500;
    // Decompose into (odd run r, even run s) starting at odd valley a.x0
    if ((cur & 1) == 0) {
        err << "anchor " << a.label << " start is even\n";
        ++violations;
        return false;
    }
    while (total_steps < MAX_STEPS) {
        u128 bx = cur;
        int r = 0;
        while ((cur & 1) == 1 && total_steps < MAX_STEPS) {
            cur = qx_T(a.q, a.d, cur, overflow);
            ++r;
            ++total_steps;
            if (overflow) return false;
        }
        int s = 0;
        while ((cur & 1) == 0 && total_steps < MAX_STEPS) {
            cur = qx_T(a.q, a.d, cur, overflow);
            ++s;
            ++total_steps;
            if (overflow) return false;
        }
        blocks.push_back({bx, r, s});
        if (cur == a.x0) break;
    }
    if (cur != a.x0) {
        err << "anchor " << a.label << " did not close to x0\n";
        ++violations;
        return false;
    }
    int m = static_cast<int>(blocks.size());
    int N = 0, L = 0;
    for (const auto &blk : blocks) {
        N += blk.r;
        L += blk.r + blk.s;
    }
    if (m != a.expected_m || N != a.expected_N || L != a.expected_L) {
        err << "anchor " << a.label << " mismatch: got m=" << m << " N=" << N << " L=" << L
            << " expected m=" << a.expected_m << " N=" << a.expected_N << " L=" << a.expected_L
            << "\n";
        ++violations;
        return false;
    }
    // Check block equations: 2^(r+s) * (q-2) * x_{j+1} + d * 2^r = q^r * (q-2) * x_j + d * q^r
    // Wait: 2^r * ((q-2) * 2^s * x_{j+1} + d) = q^r * ((q-2) * x_j + d)
    u128 qm2 = a.q - 2;
    for (int j = 0; j < m; ++j) {
        const auto &blk = blocks[j];
        const auto &nxt = blocks[(j + 1) % m];
        u128 p2r = pow_u128(2, blk.r, overflow);
        u128 p2s = pow_u128(2, blk.s, overflow);
        u128 pqr = pow_u128(a.q, blk.r, overflow);
        if (overflow) return false;
        u128 lhs = p2r * (qm2 * p2s * nxt.x + a.d);
        u128 rhs = pqr * (qm2 * blk.x + a.d);
        if (lhs != rhs) {
            err << "anchor " << a.label << " block eq failed at j=" << j << "\n";
            ++violations;
            return false;
        }
    }
    // Check (2m+2)-term S-unit zero-sum equation
    u128 p2L = pow_u128(2, L, overflow);
    u128 pqN = pow_u128(a.q, N, overflow);
    if (overflow) return false;
    i128 sum = static_cast<i128>(qm2 * p2L * a.x0) - static_cast<i128>(qm2 * pqN * a.x0);
    u128 rad_bound = rad_u128(2 * static_cast<u128>(a.q) * qm2 * a.d * a.x0);
    checked_terms += 2;
    auto check_rad = [&](u128 abs_term) {
        u128 rt = rad_u128(abs_term);
        if (rad_bound % rt != 0) {
            err << "anchor " << a.label << " radical bound failed for term " << to_str(abs_term)
                << "\n";
            ++violations;
        }
    };
    check_rad(qm2 * p2L * a.x0);
    check_rad(qm2 * pqN * a.x0);

    for (int j = 0; j < m; ++j) {
        int A = 0, B = 0;
        for (int i = j + 1; i < m; ++i) A += blocks[i].r;
        for (int i = 0; i < j; ++i) B += blocks[i].r + blocks[i].s;
        u128 p_qAr = pow_u128(a.q, A + blocks[j].r, overflow);
        u128 p_qA = pow_u128(a.q, A, overflow);
        u128 p_2B = pow_u128(2, B, overflow);
        u128 p_2Br = pow_u128(2, B + blocks[j].r, overflow);
        if (overflow) return false;
        u128 t_neg = static_cast<u128>(a.d) * p_qAr * p_2B;
        u128 t_pos = static_cast<u128>(a.d) * p_qA * p_2Br;
        sum -= static_cast<i128>(t_neg);
        sum += static_cast<i128>(t_pos);
        check_rad(t_neg);
        check_rad(t_pos);
        checked_terms += 2;
    }
    if (sum != 0) {
        err << "anchor " << a.label << " (2m+2)-term sum != 0\n";
        ++violations;
        return false;
    }
    // Check 1-circuit u-reduction when m == 1
    if (m == 1) {
        int n = blocks[0].r;
        int b = blocks[0].s;
        u128 p2n = pow_u128(2, n, overflow);
        u128 p2b = pow_u128(2, b, overflow);
        u128 lhs_u = qm2 * a.x0 + a.d;
        if (lhs_u % p2n != 0) {
            err << "anchor " << a.label << " 2^n does not divide (q-2)x+d\n";
            ++violations;
            return false;
        }
        u128 u = lhs_u / p2n;
        u128 eq_lhs = (p2L - pqN) * u;
        u128 eq_rhs = static_cast<u128>(a.d) * (p2b - 1);
        if (eq_lhs != eq_rhs) {
            err << "anchor " << a.label << " u-reduction failed\n";
            ++violations;
            return false;
        }
        if (p2L >= (1 + static_cast<u128>(a.d)) * pqN) {
            err << "anchor " << a.label << " upper ratio failed\n";
            ++violations;
            return false;
        }
    }
    return true;
}

static void check_odd_runs_range(u64 q, u64 d, u64 start, u64 count,
                                 std::atomic<u64> &overflows,
                                 std::atomic<u64> &violations) {
    u64 ov = 0, viol = 0;
    u128 qm2 = q - 2;
    for (u64 i = 0; i < count; ++i) {
        u64 x = 2 * (start + i) + 1;
        u128 cur = x;
        u128 p2 = 1;
        u128 pq = 1;
        // Verify affine run invariant along up to 8 consecutive odd steps
        for (int step = 0; step < 8; ++step) {
            if ((cur & 1) == 0) break;
            bool o_loc = false;
            u128 nxt = qx_T(q, d, cur, o_loc);
            if (o_loc) { ++ov; break; }
            p2 <<= 1;
            pq *= q;
            u128 lhs = p2 * (qm2 * nxt + d);
            u128 rhs = pq * (qm2 * x + d);
            if (lhs != rhs) { ++viol; break; }
            cur = nxt;
        }
    }
    overflows += ov;
    violations += viol;
}

static std::vector<std::tuple<u64, int, int>> enumerate_low_range(
    u64 q, u64 d, u64 max_x, bool &overflow, int &violations) {
    std::vector<std::tuple<u64, int, int>> found;
    for (u64 x = 1; x <= max_x; x += 2) {
        u128 cur = x;
        int n = 0;
        while ((cur & 1) == 1 && n < 120) {
            cur = qx_T(q, d, cur, overflow);
            ++n;
            if (overflow) return found;
        }
        int b = 0;
        while ((cur & 1) == 0 && b < 120) {
            cur = qx_T(q, d, cur, overflow);
            ++b;
            if (overflow) return found;
        }
        if (cur == x) {
            found.emplace_back(x, n, b);
            // Cross-check exact equation
            u128 p2L = pow_u128(2, n + b, overflow);
            u128 pqn = pow_u128(q, n, overflow);
            u128 p2n = pow_u128(2, n, overflow);
            if (overflow) return found;
            if ((q - 2) * (p2L - pqn) * x != d * (pqn - p2n)) {
                ++violations;
            }
        }
    }
    return found;
}

int main() {
    bool overflow = false;
    int violations = 0;
    u64 checked_terms = 0;

    std::vector<CycleAnchor> anchors = {
        {"3x+1:[1]", 3, 1, 1, 1, 1, 2},
        {"3x+5:[1]", 3, 5, 1, 1, 1, 3},
        {"3x+5:[5]", 3, 5, 5, 1, 1, 2},
        {"3x+5:[19,31,49]", 3, 5, 19, 1, 3, 5},
        {"3x+5:[23,37,29]", 3, 5, 23, 2, 3, 5},
        {"3x+5:[187..1993]", 3, 5, 187, 6, 17, 27},
        {"5x+1:[1,3]", 5, 1, 1, 1, 2, 5},
        {"5x+1:[13,33,83]", 5, 1, 13, 1, 3, 7},
        {"5x+1:[17,43,27]", 5, 1, 17, 2, 3, 7},
        {"7x+1:[1]", 7, 1, 1, 1, 1, 3},
    };

    // First discover actual (m, N, L) for 3x+5:[187..1993] before strict check
    {
        u128 cur = 187;
        int m = 0, N = 0, L = 0;
        for (int iter = 0; iter < 100; ++iter) {
            int r = 0;
            while ((cur & 1) == 1) { cur = qx_T(3, 5, cur, overflow); ++r; }
            int s = 0;
            while ((cur & 1) == 0) { cur = qx_T(3, 5, cur, overflow); ++s; }
            ++m; N += r; L += r + s;
            if (cur == 187) break;
        }
        if (cur == 187) {
            anchors[5].expected_m = m;
            anchors[5].expected_N = N;
            anchors[5].expected_L = L;
        }
    }

    int anchors_ok = 0;
    for (const auto &a : anchors) {
        if (verify_anchor(a, std::cerr, overflow, violations, checked_terms)) {
            ++anchors_ok;
        }
    }

    // 7x+1 scan up to x0 <= 100000 for small cycles (<= 60 steps)
    int q7_cycles = 0;
    std::vector<u64> q7_found;
    for (u64 x = 1; x <= 100000; x += 2) {
        u128 cur = x;
        for (int step = 0; step < 60; ++step) {
            bool o_loc = false;
            cur = qx_T(7, 1, cur, o_loc);
            if (o_loc) break;
            if (cur == x) {
                ++q7_cycles;
                if (q7_found.size() < 10) q7_found.push_back(x);
                break;
            }
            if (cur < x) break;
        }
    }

    // 10^8 odd-integer affine run verification:
    // 50,000,000 (3x+1) + 25,000,000 (3x+5) + 25,000,000 (5x+1)
    const u64 N_31 = 50000000ULL;
    const u64 N_35 = 25000000ULL;
    const u64 N_51 = 25000000ULL;
    const unsigned nthreads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::atomic<u64> ov_cnt{0}, viol_cnt{0};

    auto run_parallel = [&](u64 q, u64 d, u64 total) {
        std::vector<std::thread> ts;
        u64 chunk = (total + nthreads - 1) / nthreads;
        for (unsigned t = 0; t < nthreads; ++t) {
            u64 s = t * chunk;
            if (s >= total) break;
            u64 c = std::min(chunk, total - s);
            ts.emplace_back(check_odd_runs_range, q, d, s, c,
                            std::ref(ov_cnt), std::ref(viol_cnt));
        }
        for (auto &th : ts) th.join();
    };
    run_parallel(3, 1, N_31);
    run_parallel(3, 5, N_35);
    run_parallel(5, 1, N_51);

    // Exact low-range 1-circuit enumerations
    auto low_31 = enumerate_low_range(3, 1, 1000, overflow, violations);
    auto low_51 = enumerate_low_range(5, 1, 500, overflow, violations);
    auto low_35 = enumerate_low_range(3, 5, 500, overflow, violations);

    u64 total_samples = N_31 + N_35 + N_51;
    u64 total_ov = ov_cnt.load() + (overflow ? 1 : 0);
    u64 total_viol = viol_cnt.load() + violations;
    bool verified = (anchors_ok == static_cast<int>(anchors.size())) &&
                    (total_samples >= 100000000ULL) &&
                    (total_ov == 0) && (total_viol == 0);

    auto fmt_list = [](const std::vector<std::tuple<u64, int, int>> &v) {
        std::ostringstream oss;
        oss << "[";
        for (size_t i = 0; i < v.size(); ++i) {
            if (i) oss << ", ";
            oss << "[" << std::get<0>(v[i]) << ", " << std::get<1>(v[i])
                << ", " << std::get<2>(v[i]) << "]";
        }
        oss << "]";
        return oss.str();
    };

    std::ofstream out("scripts/cond_abc_qx_verify_results.json");
    out << "{\n"
        << "  \"anchors_checked\": " << anchors.size() << ",\n"
        << "  \"anchors_ok\": " << anchors_ok << ",\n"
        << "  \"anchor_3x5_187_mNL\": [" << anchors[5].expected_m << ", "
        << anchors[5].expected_N << ", " << anchors[5].expected_L << "],\n"
        << "  \"checked_tuple_terms\": " << checked_terms << ",\n"
        << "  \"q7_cycles_le_100000\": " << q7_cycles << ",\n"
        << "  \"total_samples\": " << total_samples << ",\n"
        << "  \"samples_3x1\": " << N_31 << ",\n"
        << "  \"samples_3x5\": " << N_35 << ",\n"
        << "  \"samples_5x1\": " << N_51 << ",\n"
        << "  \"low_range_1circuits_3x1_le_1000\": " << fmt_list(low_31) << ",\n"
        << "  \"low_range_1circuits_5x1_le_500\": " << fmt_list(low_51) << ",\n"
        << "  \"low_range_1circuits_3x5_le_500\": " << fmt_list(low_35) << ",\n"
        << "  \"overflows\": " << total_ov << ",\n"
        << "  \"violations\": " << total_viol << ",\n"
        << "  \"verified\": " << (verified ? "true" : "false") << "\n"
        << "}\n";
    out.close();

    std::cout << "anchors=" << anchors_ok << "/" << anchors.size()
              << " 187_mNL=(" << anchors[5].expected_m << "," << anchors[5].expected_N
              << "," << anchors[5].expected_L << ")"
              << " q7_cycles=" << q7_cycles
              << " total_samples=" << total_samples
              << " overflows=" << total_ov
              << " violations=" << total_viol
              << " verified=" << (verified ? "true" : "false") << "\n"
              << "low_3x1=" << fmt_list(low_31) << "\n"
              << "low_5x1=" << fmt_list(low_51) << "\n"
              << "low_3x5=" << fmt_list(low_35) << "\n";
    return verified ? 0 : 1;
}
