# Route A Stage 0 Audit: `openai/math` Family 383 Interfaces & Conditional Strategy

> **Date**: 2026-12-24
> **Upstream**: `openai/math` Family 383 (`lean/docs/383.md`, `lean/ComparatorChallenges/*.lean`)
> **Local Archive**: [docs/references/openai_math_383/](references/openai_math_383/)

## 1. Academic Boundary & Verification Posture

1. **External Status**: The Lean 4 formalization accompanying `openai/math` Family 383 has been independently compiled with zero `sorry`, **but full traditional human peer review is still pending** (including equivalence checks between the 82-page natural-language paper and the Lean comparator statements).
2. **Strict Conditional Discipline**:
   - We do **not** claim the $abc$ conjecture is unconditionally settled or that Collatz is resolved.
   - We declare **zero custom `axiom`s** and **zero `native_decide`**. Every upstream claim is encoded verbatim as an explicit pure-`Prop` hypothesis parameter (`h_abc : ...`, `h_higher : ...`).
   - All exported theorems in `CollatzLab/GenCollatzCycle.lean` and `CollatzLab/EffectiveABCCycle.lean` must pass `lake build` with zero errors, zero warnings, zero `sorry`, and `#print axioms` restricted to subsets of `[propext, Classical.choice, Quot.sound]`.
   - Note: `/home/canary/Documents/Codex/` is untouched.

## 2. Exact Interface Audit of Archived Family 383 Files

Archived read-only copies:
- [383.md](references/openai_math_383/383.md)
- [EffectiveABC.lean](references/openai_math_383/EffectiveABC.lean)
- [SharpHigherABC.lean](references/openai_math_383/SharpHigherABC.lean)
- [MinimalFourTermException.lean](references/openai_math_383/MinimalFourTermException.lean)
- [EffectiveVojta.lean](references/openai_math_383/EffectiveVojta.lean)

### 2.1 `EffectiveABC.lean` (`OAI.NumberTheory.ABC.Effective`)
- `radical (n : ℕ) : ℕ := n.primeFactors.prod id`
- `Admissible (a, b, c) := 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b`
- **Four-level exponential tower**:
  - `eta δ := δ / (1 + 2 * δ)`
  - `wittLength η := 2 ^ ⌈64000 / η⌉₊`
  - `digitCount η := 2 ^ ((wittLength η) ^ 50)`
  - `heightThreshold η := 2 ^ ((digitCount η) ^ 3)`
  - `cutoff δ := 3 ^ heightThreshold (eta δ)`
- Core inequality `explicit_abc_bound`:
  `(c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)`.
- **Computational caveat**: `cutoff δ` is astronomical; never attempt brute-force enumeration up to `cutoff δ`. Parameterize theorems for arbitrary `(K, δ)` satisfying `EffectiveABCBound K δ`, and instantiate `K = cutoff δ` as a direct corollary.

### 2.2 `SharpHigherABC.lean` (`OAI.NumberTheory.Vojta.Unbounded`)
- `tupleHeight a := Height.logHeight a / Module.finrank ℚ E`
- `radical a := ∑ᶠ v : HeightOneSpectrum (𝓞 E), if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E`
  - **Key cancellation property**: primes dividing *all* coordinates to the exact same valuation contribute `0` (projective invariance).
- `charge F E` (relative ramification $T(E/F)$): equals **`0`** when $F = E = \mathbb{Q}$.
- `cost u F`: equals **`1`** when $F = \mathbb{Q}$ (since `discr ℚ = 1`, `finrank ℚ ℚ = 1`).
- `ratioField F a`: when $F = E = \mathbb{Q}$, `Module.finrank ℚ (ratioField ℚ a) ≤ 1`.
- **Existential caveat for `n ≥ 3`**: `sharp_higher_abc` asserts `∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧ ∀ u > 0, ∃ C : ℝ, ...`. Thus both the exceptional hypersurface `P` and the additive constant `C` are **existential** (non-explicit) for `n ≥ 3` (i.e., ≥ 4 terms).

### 2.3 `MinimalFourTermException.lean` (`OAI.NumberTheory.Vojta.Unbounded.Four`)
- On the 4-term plane `coords ![1, x 0, x 1, -1 - x 0 - x 1]`:
  - `Box c s` triggers when `g = 0 ∧ m ≥ c * (r - 2)` or `g = 1 ∧ m ≥ c * r`.
  - For every `c > 1`, `Box c s` contains all **three** vanishing 2-term subsum lines (`g = 0, m = 1, r = 2`).
  - For `1 < c ≤ 2`, `Box c s` also contains degree-2 rational curves such as $1 + 2t + t^2 - (t+1)^2 = 0$ (`g = 0, m = 2, r = 3`).
- For generalized `3x+d` 1-circuits (`a₀ = 2^(n+b)*x`, `a₁ = -3^n*x`, `a₂ = -d*3^n`, `a₃ = d*2^n`), all three 2-term subsums (`a₀+a₁`, `a₀+a₂`, `a₀+a₃`) are strictly nonzero.

### 2.4 `EffectiveVojta.lean` (`OAI.NumberTheory.EffectiveVojta.Solvers`)
- `solve_correct` and `prescribed_correct` assert `Partrec` computability of a proper closed exceptional set and constant from a finite scheme encoding (`Problem.Encoded`).
- They do **not** provide closed-form polynomials or explicit bounds for the degenerate sub-zero-sum stratification of general `m`-cycles (`m ≥ 2`).

## 3. Resulting Dual-Track Formalization Strategy

1. **Track 1a (3-term `EffectiveABC`, zero exceptions, zero Baker)**:
   For every odd `d ≥ 1` and generalized `3x+d` 1-circuit `IsGenOneCircuit d x n b`, 2-adic `q`-reduction (`x + d = 2^n * q`) yields `(2^(n+b) - 3^n) * q = d * (2^b - 1)`, reducing to a pure 3-term relation `3^n + Δ = 2^(n+b)` (up to gcd normalization!) where `Δ = 2^(n+b) - 3^n ∣ d * (2^b - 1)` and `2^(5b) < (1+d)^5 * 2^(3n)`. Applying `EffectiveABCBound K δ` (`0 < δ < 5/3`) unconditionally rules out large `n, b, x` with **no exceptional locus** and **no Baker hypothesis**. We also formalize `naive_three_term_abc_vacuous` as a negative control.
2. **Track 1b & Track 2 (`SharpHigherABC` for generalized `3x+d` `m`-cycles)**:
   Every `m`-cycle admits a `(2m+2)`-term `{2,3}`-unit zero-sum tuple `genMCycleTuple` with `gcd ∣ d` and `ℚ`-radical `≤ log(6*d*x₀)`. Outside the exceptional hypersurface `P(a) ≠ 0`:
   - Combining with the elementary Baker-free bound `x₀ < m*d*2^L` already locks `L < (ε*log(m*d) + (1+ε)*log(6*d) + log d + C) / ((1-ε)*log 2)` for any `0 < ε < 1`;
   - Combining with `BakerLog23Bound C_B D` yields the sharper `L * log 2 < ε*D*log L + O_{m,d,C_B,C,ε}(1)` valid for all `ε > 0`.
   - Honest statement boundary: because `sharp_higher_abc` provides existential `P` and `C`, our `m`-cycle theorem states the exact explicit formula given `(P, C)` and existential `(P, Lmax)` from `SharpHigherABCHyp`, without claiming to compute `C` or eliminate arbitrary degenerate subvarieties for `m ≥ 2`.
