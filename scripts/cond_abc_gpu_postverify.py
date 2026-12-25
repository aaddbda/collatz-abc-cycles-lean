#!/usr/bin/env python3
"""Exact arbitrary-precision post-verifier for RX 7900 XT 10^10 scan."""
import json
import sys


def qx_T(q: int, d: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else (q * n + d) // 2


def check_candidate(q: int, d: int, x0: int):
    cur = x0
    k0 = 0
    while cur % 2 == 1:
        cur = qx_T(q, d, cur)
        k0 += 1
    b0 = 0
    while cur % 2 == 0:
        cur //= 2
        b0 += 1
    if cur == x0:
        return ("1-circuit", x0, x0, k0, b0, 0, 0)
    if cur < x0:
        return None
    x1 = cur
    k1 = 0
    while cur % 2 == 1:
        cur = qx_T(q, d, cur)
        k1 += 1
    b1 = 0
    while cur % 2 == 0:
        cur //= 2
        b1 += 1
    if cur == x0:
        return ("2-cycle", x0, x1, k0, b0, k1, b1)
    return None


def verify_hit_algebra(q: int, d: int, h: dict):
    x0, k0, b0 = h["x0"], h["k0"], h["b0"]
    if h["kind"] == 1:
        lhs = (q - 2) * (2**(k0 + b0) - q**k0) * x0
        rhs = d * (q**k0 - 2**k0)
        assert lhs == rhs, f"1-circuit eq fail for {q}x+{d}: {h}"
        assert ((q - 2) * x0 + d) % (2**k0) == 0
        u = ((q - 2) * x0 + d) // (2**k0)
        assert (2**(k0 + b0) - q**k0) * u == d * (2**b0 - 1)
    elif h["kind"] == 2:
        x1, k1, b1 = h["x1"], h["k1"], h["b1"]
        assert 2**(k0 + b0) * (q - 2) * x1 + d * 2**k0 == q**k0 * (q - 2) * x0 + d * q**k0
        assert 2**(k1 + b1) * (q - 2) * x0 + d * 2**k1 == q**k1 * (q - 2) * x1 + d * q**k1
        N = k0 + k1
        L = k0 + b0 + k1 + b1
        lhs = (q - 2) * (2**L - q**N) * x0
        rhs = d * (q**k1 * (q**k0 - 2**k0) + 2**(k0 + b0) * (q**k1 - 2**k1))
        assert lhs == rhs, f"2-cycle eq fail for {q}x+{d}: {h}"
    else:
        raise AssertionError(f"Unknown kind {h}")


def main():
    path = "scripts/cond_abc_gpu_1e10_results.json"
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)

    assert data["total_odd_scanned"] == 15000000000, data["total_odd_scanned"]
    unresolved = 0
    extra_from_ovf = 0
    all_hits_summary = {}

    for m in data["maps"]:
        q, d, name = m["q"], m["d"], m["name"]
        assert not m["overflow_candidates_truncated"], f"Overflow buffer truncated for {name}"
        assert len(m["overflow_candidates"]) == m["gpu_overflow_count"]
        # Verify every GPU hit
        seen = set()
        for h in m["hits"]:
            res = check_candidate(q, d, h["x0"])
            assert res is not None, f"False GPU hit {name}: {h}"
            verify_hit_algebra(q, d, h)
            seen.add((h["kind"], h["x0"]))
        # Verify every GPU overflow candidate in exact arbitrary-precision arithmetic
        ovf_hits = []
        for x0 in m["overflow_candidates"]:
            res = check_candidate(q, d, x0)
            if res is not None:
                kind = 1 if res[0] == "1-circuit" else 2
                if (kind, x0) not in seen:
                    extra_from_ovf += 1
                    ovf_hits.append(res)
                    seen.add((kind, x0))
        m["overflow_resolved_exact"] = len(m["overflow_candidates"])
        m["overflow_extra_hits"] = [list(r) for r in ovf_hits]
        all_hits_summary[name] = sorted(list(seen))
        # Cross-check CPU 1e7 counts against GPU hits with x0 <= 10^7
        gpu_c1_1e7 = sum(1 for k, x0 in seen if k == 1 and x0 <= 10000000)
        gpu_c2_1e7 = sum(1 for k, x0 in seen if k == 2 and x0 <= 10000000)
        assert gpu_c1_1e7 == m["cpu_1e7_c1"], f"{name} c1 mismatch {gpu_c1_1e7} vs {m['cpu_1e7_c1']}"
        assert gpu_c2_1e7 == m["cpu_1e7_c2"], f"{name} c2 mismatch {gpu_c2_1e7} vs {m['cpu_1e7_c2']}"
        print(f"[{name}] hits_verified={len(m['hits'])} ovf_resolved={len(m['overflow_candidates'])} "
              f"ovf_extra_hits={len(ovf_hits)} summary={all_hits_summary[name]}")

    # Confirm all blueprint regression anchors are present
    assert (1, 1) in all_hits_summary["3x+1"]
    for a in [(1, 1), (1, 5), (1, 19), (2, 23)]:
        assert a in all_hits_summary["3x+5"], f"Missing 3x+5 anchor {a}"
    for a in [(1, 1), (1, 13), (2, 17)]:
        assert a in all_hits_summary["5x+1"], f"Missing 5x+1 anchor {a}"

    data["unresolved_overflows"] = unresolved
    data["extra_hits_from_overflows"] = extra_from_ovf
    data["post_verified"] = True
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=2)
    print(f"POST_VERIFIED=true total_odd_scanned={data['total_odd_scanned']} "
          f"unresolved_overflows={unresolved} extra_hits_from_overflows={extra_from_ovf}")


if __name__ == "__main__":
    sys.exit(main())
