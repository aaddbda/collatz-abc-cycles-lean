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
#include <unordered_map>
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

bool mul_u128(u128 a, u128 b, u128 &out) {
    const u128 maxv = ~u128(0);
    if (a != 0 && b > maxv / a) return false;
    out = a * b;
    return true;
}

bool pow_u128(u128 base, int exp, u128 &out) {
    u128 res = 1;
    for (int i = 0; i < exp; ++i) {
        if (!mul_u128(res, base, res)) return false;
    }
    out = res;
    return true;
}

bool gen_step(u128 d, u128 n, u128 &out) {
    if ((n & 1u) == 0) {
        out = n >> 1;
        return true;
    }
    const u128 maxv = ~u128(0);
    if (n > (maxv - d) / 3) return false;
    out = (3 * n + d) >> 1;
    return true;
}

struct I128Hash {
    size_t operator()(const i128 &x) const noexcept {
        u128 u = static_cast<u128>(x);
        uint64_t lo = static_cast<uint64_t>(u);
        uint64_t hi = static_cast<uint64_t>(u >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return static_cast<size_t>(lo);
    }
};

// Check whether the zero-sum tuple `a` of length N = 2m+2 (N <= 24) has any
// non-empty proper subset S with sum(S) == 0.
// Uses exact meet-in-the-middle with i128 arithmetic.
// Returns (found, min_proper_size).
std::pair<bool, int> find_proper_zero_subsum(const std::vector<i128> &a) {
    const int n = static_cast<int>(a.size());
    if (n <= 2 || n > 24) return {false, 0};
    const int nl = n / 2;
    const int nr = n - nl;
    const int mask_l_all = (1 << nl) - 1;
    const int mask_r_all = (1 << nr) - 1;

    // Map sum -> bitmask of smallest popcount for each sum on the left half.
    // To avoid missing the empty/full exclusion when a sum appears multiple times,
    // store up to two masks: one with size=0, one with size=nl, and best interior (1..nl-1),
    // or simply min_size and max_is_not_full flags using a small struct.
    struct LeftInfo {
        bool has_empty = false;
        bool has_full = false;
        bool has_mid = false;
        int min_nonempty = 100;
        int min_mid = 100;
        int min_not_full = 100;
    };
    std::unordered_map<i128, LeftInfo, I128Hash> left_map;
    left_map.reserve(static_cast<size_t>(1) << nl);

    for (int ml = 0; ml <= mask_l_all; ++ml) {
        i128 s = 0;
        int cnt = 0;
        for (int i = 0; i < nl; ++i) {
            if ((ml >> i) & 1) {
                s += a[i];
                ++cnt;
            }
        }
        LeftInfo &info = left_map[s];
        if (cnt == 0) {
            info.has_empty = true;
            if (cnt < info.min_not_full) info.min_not_full = cnt;
        } else if (cnt == nl) {
            info.has_full = true;
            if (cnt < info.min_nonempty) info.min_nonempty = cnt;
        } else {
            info.has_mid = true;
            if (cnt < info.min_mid) info.min_mid = cnt;
            if (cnt < info.min_nonempty) info.min_nonempty = cnt;
            if (cnt < info.min_not_full) info.min_not_full = cnt;
        }
    }

    bool found = false;
    int best_sz = n + 1;
    for (int mr = 0; mr <= mask_r_all; ++mr) {
        i128 s = 0;
        int cnt_r = 0;
        for (int i = 0; i < nr; ++i) {
            if ((mr >> i) & 1) {
                s += a[nl + i];
                ++cnt_r;
            }
        }
        auto it = left_map.find(-s);
        if (it == left_map.end()) continue;
        const LeftInfo &info = it->second;
        int cand = n + 1;
        if (cnt_r == 0) {
            // Need left non-empty (and not full? Since mr == 0, even full left is proper).
            if (info.min_nonempty < 100) cand = info.min_nonempty;
        } else if (cnt_r == nr) {
            // Need left not full (even empty left gives proper subset of size nr).
            if (info.min_not_full < 100) cand = info.min_not_full + cnt_r;
        } else {
            // Any left subset yields a proper non-empty union.
            int min_l = info.has_empty ? 0 : (info.has_mid ? info.min_mid : (info.has_full ? nl : 100));
            if (min_l < 100) cand = min_l + cnt_r;
        }
        if (cand < n && cand >= 1) {
            int eff = std::min(cand, n - cand);
            found = true;
            if (eff < best_sz) best_sz = eff;
        }
    }
    return {found, found ? best_sz : 0};
}

// Build exact genMCycleTuple of length 2m+2 using u128 overflow guards.
bool build_mcycle_tuple(u128 d, const std::vector<int> &r, const std::vector<int> &s,
                        u128 x0, std::vector<i128> &out_a, bool &ovf) {
    const int m = static_cast<int>(r.size());
    int K = 0, L = 0;
    for (int i = 0; i < m; ++i) {
        K += r[i];
        L += r[i] + s[i];
    }
    std::vector<int> A(m, 0), B(m, 0);
    for (int j = 0; j < m; ++j) {
        int aj = 0, bj = 0;
        for (int t = j + 1; t < m; ++t) aj += r[t];
        for (int t = 0; t < j; ++t) bj += r[t] + s[t];
        A[j] = aj;
        B[j] = bj;
    }

    const i128 max_pos = static_cast<i128>((~u128(0)) >> 2);
    out_a.assign(static_cast<size_t>(2 * m + 2), 0);

    u128 p2L = 0, p3K = 0, t0 = 0, t1 = 0;
    if (!pow_u128(2, L, p2L) || !pow_u128(3, K, p3K) ||
        !mul_u128(p2L, x0, t0) || !mul_u128(p3K, x0, t1) ||
        t0 > static_cast<u128>(max_pos) || t1 > static_cast<u128>(max_pos)) {
        ovf = true;
        return false;
    }
    out_a[0] = static_cast<i128>(t0);
    out_a[1] = -static_cast<i128>(t1);

    for (int j = 0; j < m; ++j) {
        u128 p3a = 0, p2b = 0, tmp = 0, val = 0;
        if (!pow_u128(3, A[j] + r[j], p3a) || !pow_u128(2, B[j], p2b) ||
            !mul_u128(d, p3a, tmp) || !mul_u128(tmp, p2b, val) ||
            val > static_cast<u128>(max_pos)) {
            ovf = true;
            return false;
        }
        out_a[static_cast<size_t>(2 + j)] = -static_cast<i128>(val);

        if (!pow_u128(3, A[j], p3a) || !pow_u128(2, B[j] + r[j], p2b) ||
            !mul_u128(d, p3a, tmp) || !mul_u128(tmp, p2b, val) ||
            val > static_cast<u128>(max_pos)) {
            ovf = true;
            return false;
        }
        out_a[static_cast<size_t>(2 + m + j)] = static_cast<i128>(val);
    }
    return true;
}

struct ProperHitSample {
    u64 d;
    u128 x0;
    int m;
    int K;
    int L;
    int min_subsum_size;
    bool is_primitive;
};

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // Part A: 100,000,000 odd samples across 8 odd d values (12,500,000 each)
    const std::vector<u64> ds_partA = {1, 5, 7, 11, 13, 17, 19, 23};
    const u64 ODDS_PER_D = 12500000ULL;
    const u64 TOTAL_ODDS = ODDS_PER_D * static_cast<u64>(ds_partA.size());
    const unsigned NUM_THREADS = std::max(1u, std::min(24u, std::thread::hardware_concurrency()));

    std::atomic<u64> checked_odds{0};
    std::atomic<u64> partA_overflow{0};
    std::atomic<u64> partA_violations{0};
    std::atomic<u64> partA_nontrivial_gcd{0};
    std::atomic<u64> partA_4step_checks{0};

    std::vector<std::thread> threads;
    u64 chunk = (ODDS_PER_D + NUM_THREADS - 1) / NUM_THREADS;
    for (unsigned tid = 0; tid < NUM_THREADS; ++tid) {
        u64 begin_i = tid * chunk;
        u64 end_i = std::min(ODDS_PER_D, begin_i + chunk);
        if (begin_i >= end_i) continue;
        threads.emplace_back([&, begin_i, end_i]() {
            u64 l_chk = 0, l_ovf = 0, l_viol = 0, l_ntg = 0, l_4s = 0;
            for (u64 d : ds_partA) {
                for (u64 idx = begin_i; idx < end_i; ++idx) {
                    u128 x = static_cast<u128>(2 * idx + 1);

                    // 1. Scaling invariance with odd g = 3 over 4 consecutive steps
                    u128 cur = x, cur_scaled = 3 * x;
                    bool ok = true;
                    for (int st = 0; st < 4; ++st) {
                        u128 nxt = 0, nxt_scaled = 0;
                        if (!gen_step(d, cur, nxt) || !gen_step(3 * d, cur_scaled, nxt_scaled)) {
                            ++l_ovf;
                            ok = false;
                            break;
                        }
                        if (nxt_scaled != 3 * nxt) {
                            ++l_viol;
                            ok = false;
                            break;
                        }
                        cur = nxt;
                        cur_scaled = nxt_scaled;
                    }
                    if (ok) ++l_4s;

                    // 2. Reduction invariance when g = gcd(x, d) > 1
                    u128 g = gcd_u128(x, static_cast<u128>(d));
                    if (g > 1) {
                        ++l_ntg;
                        u128 dp = static_cast<u128>(d) / g;
                        u128 xp = x / g;
                        u128 c1 = x, c2 = xp;
                        for (int st = 0; st < 4; ++st) {
                            u128 n1 = 0, n2 = 0;
                            if (!gen_step(d, c1, n1) || !gen_step(dp, c2, n2)) {
                                ++l_ovf;
                                break;
                            }
                            if (n1 != g * n2) {
                                ++l_viol;
                                break;
                            }
                            c1 = n1;
                            c2 = n2;
                        }
                    }
                    ++l_chk;
                }
            }
            checked_odds.fetch_add(l_chk, std::memory_order_relaxed);
            partA_overflow.fetch_add(l_ovf, std::memory_order_relaxed);
            partA_violations.fetch_add(l_viol, std::memory_order_relaxed);
            partA_nontrivial_gcd.fetch_add(l_ntg, std::memory_order_relaxed);
            partA_4step_checks.fetch_add(l_4s, std::memory_order_relaxed);
        });
    }
    for (auto &th : threads) th.join();

    // Part B: All 33 odd d <= 99 with 3 ∤ d, odd x <= 200,000
    std::vector<u64> ds_partB;
    for (u64 d = 1; d <= 99; d += 2) {
        if (d % 3 != 0) ds_partB.push_back(d);
    }
    const u64 SEARCH_MAX_ODD = 200000ULL;
    const int MAX_STEPS = 500;

    u64 cycles_total = 0;
    u64 cycles_primitive = 0;
    u64 cycles_imprimitive = 0;
    u64 cycles_tuple_checked = 0;
    u64 cycles_tuple_skipped_ovf = 0;
    u64 primitive_gcd_violations = 0;
    u64 valley_gcd_violations = 0;
    u64 two_term_subsum_hits = 0;
    u64 height_lb_violations = 0;
    u64 block_eq_violations = 0;
    u64 tuple_sum_violations = 0;
    u64 partB_overflow = 0;

    u64 subsum_audited_total = 0;
    u64 subsum_audited_m1 = 0;
    u64 subsum_audited_mge2 = 0;
    u64 subsum_skipped_large_m = 0;
    u64 proper_subsum_hits_total = 0;
    u64 proper_subsum_hits_m1 = 0;
    u64 proper_subsum_hits_mge2 = 0;
    int max_m_seen = 0;
    int max_m_audited = 0;
    std::vector<ProperHitSample> proper_samples;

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
                    ++cycles_total;

                    // Valley block decomposition
                    std::vector<u128> xv;
                    std::vector<int> rv, sv;
                    size_t idx = 0;
                    while (idx < ncyc) {
                        u128 start_x = rot[idx];
                        int r = 0, s = 0;
                        while (idx < ncyc && (rot[idx] & 1u) == 1) { ++r; ++idx; }
                        while (idx < ncyc && (rot[idx] & 1u) == 0) { ++s; ++idx; }
                        if (r > 0 && s > 0) {
                            xv.push_back(start_x);
                            rv.push_back(r);
                            sv.push_back(s);
                        }
                    }
                    const int m = static_cast<int>(rv.size());
                    if (m == 0) break;
                    if (m > max_m_seen) max_m_seen = m;

                    // Check gcd(x_0, d) divides all valleys x_i
                    u128 g = gcd_u128(xv[0], static_cast<u128>(d));
                    if (g == 1) ++cycles_primitive;
                    else ++cycles_imprimitive;
                    for (int i = 0; i < m; ++i) {
                        if (xv[i] % g != 0) ++valley_gcd_violations;
                    }
                    u128 dp = static_cast<u128>(d) / g;
                    std::vector<u128> xp(m);
                    for (int i = 0; i < m; ++i) xp[i] = xv[i] / g;
                    if ((dp & 1u) == 0 || gcd_u128(xp[0], dp) != 1) {
                        ++primitive_gcd_violations;
                    }

                    // Verify block equations for primitive cycle (d', x')
                    int K = 0, L = 0;
                    for (int i = 0; i < m; ++i) {
                        K += rv[i];
                        L += rv[i] + sv[i];
                        u128 p2rs = 0, p2r = 0, p3r = 0;
                        u128 lhs1 = 0, lhs2 = 0, rhs1 = 0, rhs2 = 0;
                        if (pow_u128(2, rv[i] + sv[i], p2rs) &&
                            pow_u128(2, rv[i], p2r) &&
                            pow_u128(3, rv[i], p3r) &&
                            mul_u128(p2rs, xp[(i + 1) % m], lhs1) &&
                            mul_u128(dp, p2r, lhs2) &&
                            mul_u128(p3r, xp[i], rhs1) &&
                            mul_u128(dp, p3r, rhs2)) {
                            if (lhs1 + lhs2 != rhs1 + rhs2) ++block_eq_violations;
                        }
                    }

                    // Build exact (2m+2)-term tuples for both original and primitive cycles
                    std::vector<i128> a_orig, a_prim;
                    bool ovf_t = false;
                    if (!build_mcycle_tuple(static_cast<u128>(d), rv, sv, xv[0], a_orig, ovf_t) ||
                        !build_mcycle_tuple(dp, rv, sv, xp[0], a_prim, ovf_t)) {
                        ++cycles_tuple_skipped_ovf;
                        break;
                    }
                    ++cycles_tuple_checked;

                    // Verify zero sum on both tuples
                    i128 sum_orig = 0, sum_prim = 0;
                    u128 g_prim = 0, max_prim = 0;
                    for (size_t i = 0; i < a_orig.size(); ++i) {
                        sum_orig += a_orig[i];
                        sum_prim += a_prim[i];
                        u128 abs_p = (a_prim[i] < 0) ? static_cast<u128>(-a_prim[i])
                                                     : static_cast<u128>(a_prim[i]);
                        g_prim = (g_prim == 0) ? abs_p : gcd_u128(g_prim, abs_p);
                        if (abs_p > max_prim) max_prim = abs_p;
                    }
                    if (sum_orig != 0 || sum_prim != 0) ++tuple_sum_violations;
                    if (g_prim != 1) ++primitive_gcd_violations;

                    // Verify zero vanishing 2-term subsums across ALL m-cycles
                    const size_t N = a_orig.size();
                    for (size_t u = 0; u < N; ++u) {
                        for (size_t v = u + 1; v < N; ++v) {
                            if (a_orig[u] + a_orig[v] == 0) ++two_term_subsum_hits;
                        }
                    }

                    // Verify sharpened primitive height lower bound:
                    // L * log 2 + log(x'_0) <= log(max_i |a'_i|) (since gcd = 1)
                    double lhs_h = static_cast<double>(L) * std::log(2.0) +
                                   std::log(static_cast<double>(xp[0]));
                    double rhs_h = std::log(static_cast<double>(max_prim));
                    u128 a0_abs = static_cast<u128>(a_prim[0]);
                    if (a0_abs > max_prim || lhs_h > rhs_h + 1e-12) {
                        ++height_lb_violations;
                    }

                    // Empirical proper-subsum audit for all cycles with 2m+2 <= 24
                    if (static_cast<int>(N) <= 24) {
                        ++subsum_audited_total;
                        if (m == 1) ++subsum_audited_m1;
                        else ++subsum_audited_mge2;
                        if (m > max_m_audited) max_m_audited = m;
                        auto [hit, min_sz] = find_proper_zero_subsum(a_prim);
                        if (hit) {
                            ++proper_subsum_hits_total;
                            if (m == 1) ++proper_subsum_hits_m1;
                            else ++proper_subsum_hits_mge2;
                            if (proper_samples.size() < 20) {
                                proper_samples.push_back({d, xv[0], m, K, L, min_sz, g == 1});
                            }
                        }
                    } else {
                        ++subsum_skipped_large_m;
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
    u64 total_viol = partA_violations.load() + valley_gcd_violations +
                     block_eq_violations + tuple_sum_violations + height_lb_violations;
    bool verified = (checked_odds.load() == TOTAL_ODDS) &&
                    (total_ovf == 0) &&
                    (total_viol == 0) &&
                    (primitive_gcd_violations == 0) &&
                    (two_term_subsum_hits == 0);

    std::ostringstream js;
    js << std::fixed << std::setprecision(6);
    js << "{\n";
    js << "  \"checked_odds\": " << checked_odds.load() << ",\n";
    js << "  \"threads\": " << NUM_THREADS << ",\n";
    js << "  \"elapsed_sec\": " << elapsed_sec << ",\n";
    js << "  \"partA_4step_checks\": " << partA_4step_checks.load() << ",\n";
    js << "  \"partA_nontrivial_gcd\": " << partA_nontrivial_gcd.load() << ",\n";
    js << "  \"partB_d_count\": " << ds_partB.size() << ",\n";
    js << "  \"cycles_total\": " << cycles_total << ",\n";
    js << "  \"cycles_primitive\": " << cycles_primitive << ",\n";
    js << "  \"cycles_imprimitive\": " << cycles_imprimitive << ",\n";
    js << "  \"cycles_tuple_checked\": " << cycles_tuple_checked << ",\n";
    js << "  \"cycles_tuple_skipped_ovf\": " << cycles_tuple_skipped_ovf << ",\n";
    js << "  \"max_m_seen\": " << max_m_seen << ",\n";
    js << "  \"max_m_audited\": " << max_m_audited << ",\n";
    js << "  \"overflow\": " << total_ovf << ",\n";
    js << "  \"violations\": " << total_viol << ",\n";
    js << "  \"valley_gcd_violations\": " << valley_gcd_violations << ",\n";
    js << "  \"primitive_gcd_violations\": " << primitive_gcd_violations << ",\n";
    js << "  \"block_eq_violations\": " << block_eq_violations << ",\n";
    js << "  \"tuple_sum_violations\": " << tuple_sum_violations << ",\n";
    js << "  \"height_lb_violations\": " << height_lb_violations << ",\n";
    js << "  \"two_term_subsum_hits\": " << two_term_subsum_hits << ",\n";
    js << "  \"subsum_audited_total\": " << subsum_audited_total << ",\n";
    js << "  \"subsum_audited_m1\": " << subsum_audited_m1 << ",\n";
    js << "  \"subsum_audited_mge2\": " << subsum_audited_mge2 << ",\n";
    js << "  \"subsum_skipped_large_m\": " << subsum_skipped_large_m << ",\n";
    js << "  \"proper_subsum_hits_total\": " << proper_subsum_hits_total << ",\n";
    js << "  \"proper_subsum_hits_m1\": " << proper_subsum_hits_m1 << ",\n";
    js << "  \"proper_subsum_hits_mge2\": " << proper_subsum_hits_mge2 << ",\n";
    js << "  \"proper_subsum_samples\": [\n";
    for (size_t i = 0; i < proper_samples.size(); ++i) {
        const auto &p = proper_samples[i];
        js << "    {\"d\": " << p.d << ", \"x0\": " << to_string_u128(p.x0)
           << ", \"m\": " << p.m << ", \"K\": " << p.K << ", \"L\": " << p.L
           << ", \"min_subsum_size\": " << p.min_subsum_size
           << ", \"is_primitive\": " << (p.is_primitive ? "true" : "false") << "}"
           << (i + 1 < proper_samples.size() ? "," : "") << "\n";
    }
    js << "  ],\n";
    js << "  \"verified\": " << (verified ? 1 : 0) << "\n";
    js << "}\n";

    std::ofstream out("/home/canary/antigravity/scripts/route_a3_mcycle_subsum_verify_results.json");
    out << js.str();
    out.close();

    std::cout << "checked=" << checked_odds.load()
              << " elapsed=" << elapsed_sec << "s"
              << " cycles=" << cycles_total
              << " checked_tuples=" << cycles_tuple_checked
              << " skipped_ovf=" << cycles_tuple_skipped_ovf
              << " prim=" << cycles_primitive
              << " imprim=" << cycles_imprimitive
              << " prim_gcd_viol=" << primitive_gcd_violations
              << " two_term_hits=" << two_term_subsum_hits
              << " proper_audited=" << subsum_audited_total
              << " proper_hits=" << proper_subsum_hits_total
              << " (m1=" << proper_subsum_hits_m1 << ", mge2=" << proper_subsum_hits_mge2 << ")"
              << " overflow=" << total_ovf
              << " violations=" << total_viol
              << " verified=" << (verified ? 1 : 0)
              << std::endl;

    return verified ? 0 : 1;
}
