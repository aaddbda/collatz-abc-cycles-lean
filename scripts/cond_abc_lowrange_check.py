#!/usr/bin/env python3
"""Big-integer cross-check of all 1-circuit solutions for 3x+1, 5x+1, and 3x+5."""

def qx_T(q: int, d: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else (q * n + d) // 2

def find_one_circuits(q: int, d: int, max_x: int):
    sols = []
    # Also check via the exact Steiner equation: (q-2)*(2^(n+b) - q^n)*x = d*(q^n - 2^n)
    # Since 2^(n+b) < (1 + d/(q-2)) * q^n, for each n we can check all valid b!
    for x in range(1, max_x + 1, 2):
        # First check actual orbit 1-circuit
        cur = x
        n = 0
        while cur % 2 == 1 and n < 200:
            cur = qx_T(q, d, cur)
            n += 1
        b = 0
        while cur % 2 == 0 and b < 200:
            cur = qx_T(q, d, cur)
            b += 1
        if cur == x:
            # Verify exact identity and u-reduction
            lhs = (q - 2) * (2**(n + b) - q**n) * x
            rhs = d * (q**n - 2**n)
            assert lhs == rhs, f"Mismatch for {(q,d,x,n,b)}"
            assert ((q - 2) * x + d) % (2**n) == 0
            u = ((q - 2) * x + d) // (2**n)
            assert (2**(n + b) - q**n) * u == d * (2**b - 1)
            sols.append((x, n, b, u))
    return sols

def check_steiner_exhaustive(q: int, d: int, max_x: int, max_n: int = 500):
    sols = []
    qm2 = q - 2
    for n in range(1, max_n + 1):
        qn = q**n
        p2n = 2**n
        # Find smallest b with 2^(n+b) > q^n
        b = 1
        while 2**(n + b) <= qn:
            b += 1
        while qm2 * (2**(n + b) - qn) <= d * (qn - p2n):
            num = d * (qn - p2n)
            den = qm2 * (2**(n + b) - qn)
            if num % den == 0:
                x = num // den
                if 1 <= x <= max_x and x % 2 == 1:
                    # Also check 2^n | ((q-2)x + d)
                    if (qm2 * x + d) % p2n == 0:
                        sols.append((x, n, b))
            b += 1
    return sorted(sols)

def main():
    for label, q, d, max_x in [("3x+1", 3, 1, 1000), ("5x+1", 5, 1, 500), ("3x+5", 3, 5, 500)]:
        orb = [(x, n, b) for x, n, b, _ in find_one_circuits(q, d, max_x)]
        exh = check_steiner_exhaustive(q, d, max_x, max_n=500)
        # Note: for 3x+5, x=1 has b=2 (1->4->2->1) and check if exh has extra (e.g. non-primitive)
        print(f"{label} (x<={max_x}): orbit={orb} steiner_exh={exh}")
        assert set(orb).issubset(set(exh)), f"{orb} not subset of {exh}"
        if orb != exh:
            print(f"  NOTE extra steiner solutions: {set(exh) - set(orb)}")

    # Check 3x+5 [187..1993] exact blocks
    cur = 187
    blocks = []
    while True:
        r = 0
        while cur % 2 == 1:
            cur = qx_T(3, 5, cur)
            r += 1
        s = 0
        while cur % 2 == 0:
            cur = qx_T(3, 5, cur)
            s += 1
        blocks.append((r, s))
        if cur == 187:
            break
    print(f"3x+5 [187..]: m={len(blocks)}, N={sum(r for r,s in blocks)}, L={sum(r+s for r,s in blocks)}, blocks={blocks}")

    # Check 3x+5 [23, 37, 29] exact blocks
    cur = 23
    blocks23 = []
    while True:
        r = 0
        while cur % 2 == 1:
            cur = qx_T(3, 5, cur)
            r += 1
        s = 0
        while cur % 2 == 0:
            cur = qx_T(3, 5, cur)
            s += 1
        blocks23.append((r, s))
        if cur == 23:
            break
    print(f"3x+5 [23..]: m={len(blocks23)}, N={sum(r for r,s in blocks23)}, L={sum(r+s for r,s in blocks23)}, blocks={blocks23}")

if __name__ == "__main__":
    main()
