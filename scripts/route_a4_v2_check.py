#!/usr/bin/env python3
"""Lightweight (<1s) check of the exact 2-adic valuation profile genMCycleV2
across all 180 generalized 3x+d cycles discovered in Round 42/43 (33 odd d <= 99, 3 ∤ d)."""
import math

def gen_step(d: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2

def v2(n: int) -> int:
    n = abs(n)
    if n == 0:
        raise ValueError("v2(0)")
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c

def main():
    ds = [d for d in range(1, 100, 2) if d % 3 != 0]
    cycles = 0
    violations = 0
    max_m = 0
    for d in ds:
        seen = set()
        for xs in range(1, 200001, 2):
            path = []
            pos = {}
            cur = xs
            for _ in range(500):
                if cur in pos:
                    cyc = path[pos[cur]:]
                    ncyc = len(cyc)
                    minv = min((v for v in cyc if v % 2 == 1), default=None)
                    if minv is None or minv in seen:
                        break
                    min_idx = cyc.index(minv)
                    rot = cyc[min_idx:] + cyc[:min_idx]
                    if rot[-1] % 2 != 0:
                        for j in range(ncyc):
                            if rot[j] % 2 == 1 and rot[(j - 1) % ncyc] % 2 == 0:
                                minv = rot[j]
                                rot = rot[j:] + rot[:j]
                                break
                        if minv in seen:
                            break
                    seen.add(minv)
                    cycles += 1
                    xv, rv, sv = [], [], []
                    idx = 0
                    while idx < ncyc:
                        sx = rot[idx]
                        r = s = 0
                        while idx < ncyc and rot[idx] % 2 == 1:
                            r += 1
                            idx += 1
                        while idx < ncyc and rot[idx] % 2 == 0:
                            s += 1
                            idx += 1
                        if r > 0 and s > 0:
                            xv.append(sx)
                            rv.append(r)
                            sv.append(s)
                    m = len(rv)
                    if m > max_m:
                        max_m = m
                    K = sum(rv)
                    L = sum(rv[i] + sv[i] for i in range(m))
                    A = [sum(rv[j+1:]) for j in range(m)]
                    B = [sum(rv[t] + sv[t] for t in range(j)) for j in range(m)]
                    a = [2**L * xv[0], -(3**K * xv[0])]
                    a += [-(d * 3**(A[j] + rv[j]) * 2**B[j]) for j in range(m)]
                    a += [d * 3**A[j] * 2**(B[j] + rv[j]) for j in range(m)]
                    exp_v2 = [L, 0] + [B[j] for j in range(m)] + [B[j] + rv[j] for j in range(m)]
                    got_v2 = [v2(val) for val in a]
                    if sum(a) != 0 or got_v2 != exp_v2:
                        violations += 1
                    zeros = [i for i, v in enumerate(got_v2) if v == 0]
                    nonzero_vals = sorted(v for v in got_v2 if v > 0)
                    if zeros != [1, 2] or len(nonzero_vals) != 2 * m or len(set(nonzero_vals)) != 2 * m:
                        violations += 1
                    break
                pos[cur] = len(path)
                path.append(cur)
                cur = gen_step(d, cur)
                if cur > (1 << 100):
                    break
    print(f"cycles={cycles} max_m={max_m} v2_violations={violations} verified={1 if violations == 0 and cycles == 180 else 0}")
    if violations != 0:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
