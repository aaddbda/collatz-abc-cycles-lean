/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.EffectiveABCCycle
import all CollatzLab.EffectiveABCCycle
import all CollatzLab.SimonsDeWeger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stage 1b: Four-Term Exceptional Locus Exclusion for Generalized `3x+d` 1-Circuits

This module bridges generalized `3x+d` 1-circuits (`IsGenOneCircuit`) to the 4-term affine
interface of `openai/math` Family 383 `MinimalFourTermException.lean` (**pure `Prop` hypotheses**,
**zero custom axioms**, **zero `sorry`**, **zero `native_decide`**).

**Academic boundary**: As of 2026-12-24, `openai/math` Family 383 has compiled zero-`sorry` in
Lean 4 but remains pending full traditional human peer review. All height bounds below are pure
conditional reductions parameterized by `FourTermEstimate c S`.

Main results:
1. **Projective invariance**: `oaiRadical_smul` and `oaiTupleHeight_smul` for any nonzero scalar
   over any number field `E`.
2. **4-term affine interface** (`E = ℚ`): `fourTermCoords`, `fourTermOpenU`, `FourTermEstimate`,
   the 3 degree-1 vanishing-subsum lines `fourTermDiagLocus`, and all 12 degree-2
   Browkin–Brzeziński / Vojta conics `fourTermConic12Locus`.
3. **Unconditional curve exclusions**: for every `IsGenOneCircuit d x n b`,
   - `genOneCircuit_not_mem_diagLocus`: avoids all 3 degree-1 lines;
   - `genOneCircuitTuple_no_conic12` and `genOneCircuit_not_mem_conic12Locus`: avoids all 12
     degree-2 conics `a_k^2 = 4 * a_i * a_j` (sign filter + 2-adic parity + `2^(1+b) ≠ 12`).
4. **Cubic obstruction (vacuity negative control)** and **conditional explicit bounds**:
   - `oaiRadical_nonneg`: nonnegativity of `oaiRadical` over any number field `E`;
   - `fourTermEstimate_outside_diag_conic12_false_of_lt_three`: for every `c < 3`,
     `¬ FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ` (witnessed by
     `a(k) = (1, (2^k - 1)^3, -2^(3k), 3 * 2^k * (2^k - 1))` for `k ≥ 4`);
   - `gen_one_circuit_bound_of_fourTerm_outside_set` (`1 < c < 2`, Baker-free, outside `S`);
   - `gen_one_circuit_bound_of_fourTerm_outside_diag_conic12_and_hi` (`1 < c < 2`, Baker-free,
     explicitly assuming avoidance of the remaining higher-degree exceptional set `E_hi`);
   - `gen_one_circuit_bound_of_fourTerm_diag_and_baker` (all `c > 1`, including Brownawell–Masser
     `c = 4` where no higher-degree curves exist outside `fourTermDiagLocus`);
   - `steiner_one_circuit_bound_of_fourTerm_c4_and_baker` (standard `3x+1`, `c = 4`).
-/

public section

namespace CollatzLab

open NumberField IsDedekindDomain

/-! ## 1. Projective Invariance of `oaiRadical` and `oaiTupleHeight` -/

/-- The logarithmic radical `oaiRadical` is nonnegative over any number field `E`. -/
theorem oaiRadical_nonneg {ι E : Type} [Field E] [NumberField E] (a : ι → E) :
    0 ≤ oaiRadical a := by
  dsimp [oaiRadical]
  refine finsum_nonneg fun v => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

/-- The logarithmic radical `oaiRadical` is invariant under scaling by any nonzero `c : E`. -/
theorem oaiRadical_smul {ι E : Type} [Field E] [NumberField E]
    {c : E} (hc : c ≠ 0) (a : ι → E) :
    oaiRadical (c • a) = oaiRadical a := by
  dsimp [oaiRadical]
  refine finsum_congr fun v => ?_
  have hvc : v.valuation E c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have hiff : (∀ i j, v.valuation E ((c • a) i) = v.valuation E ((c • a) j)) ↔
      (∀ i j, v.valuation E (a i) = v.valuation E (a j)) := by
    constructor <;> intro h i j
    · have hij := h i j
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hij
      exact mul_left_cancel₀ hvc hij
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, h i j]
  classical
  simp only [Pi.smul_apply, smul_eq_mul] at hiff ⊢
  exact (if_congr hiff rfl rfl)

/-- The projective tuple height `oaiTupleHeight` is invariant under scaling by nonzero `c : E`. -/
theorem oaiTupleHeight_smul {ι E : Type} [Finite ι] [Field E] [NumberField E]
    {c : E} (hc : c ≠ 0) (a : ι → E) :
    oaiTupleHeight (c • a) = oaiTupleHeight a := by
  dsimp [oaiTupleHeight]
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight,
    Height.mulHeight_smul_eq_mulHeight a hc]

/-! ## 2. `MinimalFourTermException` Affine Interface over `ℚ` (Pure `Prop`) -/

/-- Affine 4-term coordinates `![1, u 0, u 1, -1 - u 0 - u 1]` matching
`OAI.NumberTheory.Vojta.Unbounded.Four.coords`. -/
@[expose] def fourTermCoords (u : Fin 2 → ℚ) : Fin 4 → ℚ :=
  ![1, u 0, u 1, -1 - u 0 - u 1]

/-- Complement of the four coordinate hyperplanes (`Four.U` over `ℚ`). -/
@[expose] def fourTermOpenU (u : Fin 2 → ℚ) : Prop :=
  ∀ i : Fin 4, fourTermCoords u i ≠ 0

/-- Pure `Prop` specialization of `Four.Estimate c S` to `E = ℚ` (where `cost u ℚ = 1`). -/
@[expose] def FourTermEstimate (c : ℝ) (S : Set (Fin 2 → ℚ)) : Prop :=
  ∃ C : ℝ, ∀ u : Fin 2 → ℚ, fourTermOpenU u → u ∈ S →
    oaiTupleHeight (fourTermCoords u) ≤ c * oaiRadical (fourTermCoords u) + C

/-- Union of the 3 degree-1 vanishing-2-term-subsum lines
`1 + u 0 = 0`, `1 + u 1 = 0`, and `u 0 + u 1 = 0`. -/
@[expose] def fourTermDiagLocus : Set (Fin 2 → ℚ) :=
  {u | 1 + u 0 = 0 ∨ 1 + u 1 = 0 ∨ u 0 + u 1 = 0}

/-- Union of all 12 degree-2 Browkin–Brzeziński / Vojta rational curves
`a_k^2 = 4 * a_i * a_j` (`k, i, j : Fin 4` pairwise distinct). -/
@[expose] def fourTermConic12Locus : Set (Fin 2 → ℚ) :=
  {u | ∃ k i j : Fin 4, k ≠ i ∧ k ≠ j ∧ i ≠ j ∧
    fourTermCoords u k ^ 2 = 4 * fourTermCoords u i * fourTermCoords u j}

/-! ## 3. Generalized `3x+d` 1-Circuit Affine Embedding & Unconditional Exclusions -/

/-- Exact 4-term integer tuple `(2^(n+b)*x, -3^n*x, -d*3^n, d*2^n)` of a `3x+d` 1-circuit. -/
@[expose] def genOneCircuitTuple (d x n b : ℕ) : Fin 4 → ℤ :=
  ![(2 ^ (n + b) * x : ℕ), -((3 ^ n * x : ℕ) : ℤ),
    -((d * 3 ^ n : ℕ) : ℤ), (d * 2 ^ n : ℕ)]

/-- Affine image `u = (a₁ / a₀, a₂ / a₀) ∈ ℚ²` of a generalized `3x+d` 1-circuit. -/
@[expose] def genOneCircuitAffine (d x n b : ℕ) : Fin 2 → ℚ :=
  ![-(3 ^ n : ℚ) / (2 ^ (n + b) : ℚ),
    -((d * 3 ^ n : ℕ) : ℚ) / ((2 ^ (n + b) * x : ℕ) : ℚ)]

lemma genOneCircuitTuple_ne_zero {d x n b : ℕ} (hc : IsGenOneCircuit d x n b)
    (i : Fin 4) : genOneCircuitTuple d x n b i ≠ 0 := by
  have hd_pos : 0 < d := by have := hc.hd; omega
  have hx_pos : 0 < x := hc.hx
  fin_cases i
  · change ((2 ^ (n + b) * x : ℕ) : ℤ) ≠ 0
    exact_mod_cast (Nat.mul_pos (by positivity) hx_pos).ne'
  · change -((3 ^ n * x : ℕ) : ℤ) ≠ 0
    have : 0 < 3 ^ n * x := Nat.mul_pos (by positivity) hx_pos
    omega
  · change -((d * 3 ^ n : ℕ) : ℤ) ≠ 0
    have : 0 < d * 3 ^ n := Nat.mul_pos hd_pos (by positivity)
    omega
  · change ((d * 2 ^ n : ℕ) : ℤ) ≠ 0
    exact_mod_cast (Nat.mul_pos hd_pos (by positivity)).ne'

/-- The affine coordinates equal the projective scaling of `genOneCircuitTuple` by `a₀⁻¹`. -/
theorem fourTermCoords_genOneCircuitAffine {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    fourTermCoords (genOneCircuitAffine d x n b) =
      ((genOneCircuitTuple d x n b 0 : ℚ)⁻¹) •
        (fun i : Fin 4 => (genOneCircuitTuple d x n b i : ℚ)) := by
  have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast (by have := hc.hx; omega : x ≠ 0)
  have h2L_ne : ((2 : ℚ) ^ (n + b)) ≠ 0 := by positivity
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  have hsum : (genOneCircuitTuple d x n b 0 : ℚ) +
      (genOneCircuitTuple d x n b 1 : ℚ) +
      (genOneCircuitTuple d x n b 2 : ℚ) +
      (genOneCircuitTuple d x n b 3 : ℚ) = 0 := by
    have hs := (gen_one_circuit_four_term_nondegenerate hc).1
    dsimp [genOneCircuitTuple]
    exact_mod_cast hs
  funext i
  fin_cases i
  · change (1 : ℚ) =
      ((2 ^ (n + b) * x : ℕ) : ℚ)⁻¹ * ((2 ^ (n + b) * x : ℕ) : ℚ)
    field_simp
  · change -(3 ^ n : ℚ) / (2 ^ (n + b) : ℚ) =
      ((2 ^ (n + b) * x : ℕ) : ℚ)⁻¹ * -((3 ^ n * x : ℕ) : ℚ)
    push_cast; field_simp
  · change -((d * 3 ^ n : ℕ) : ℚ) / ((2 ^ (n + b) * x : ℕ) : ℚ) =
      ((2 ^ (n + b) * x : ℕ) : ℚ)⁻¹ * -((d * 3 ^ n : ℕ) : ℚ)
    push_cast; field_simp
  · change -1 - -(3 ^ n : ℚ) / (2 ^ (n + b) : ℚ) -
        -((d * 3 ^ n : ℕ) : ℚ) / ((2 ^ (n + b) * x : ℕ) : ℚ) =
      ((2 ^ (n + b) * x : ℕ) : ℚ)⁻¹ * ((d * 2 ^ n : ℕ) : ℚ)
    dsimp [genOneCircuitTuple] at hsum
    push_cast at hsum ⊢
    field_simp
    linarith

/-- Every generalized `3x+d` 1-circuit lies in the open torus complement `fourTermOpenU`. -/
theorem fourTermOpenU_genOneCircuitAffine {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    fourTermOpenU (genOneCircuitAffine d x n b) := by
  intro i
  rw [fourTermCoords_genOneCircuitAffine hc]
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  have hai_ne : (genOneCircuitTuple d x n b i : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc i
  exact mul_ne_zero (inv_ne_zero ha0_ne) hai_ne

theorem oaiTupleHeight_genOneCircuitAffine {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    oaiTupleHeight (fourTermCoords (genOneCircuitAffine d x n b)) =
      oaiTupleHeight (fun i : Fin 4 => (genOneCircuitTuple d x n b i : ℚ)) := by
  rw [fourTermCoords_genOneCircuitAffine hc]
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  exact oaiTupleHeight_smul (inv_ne_zero ha0_ne) _

theorem oaiRadical_genOneCircuitAffine {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    oaiRadical (fourTermCoords (genOneCircuitAffine d x n b)) =
      oaiRadical (fun i : Fin 4 => (genOneCircuitTuple d x n b i : ℚ)) := by
  rw [fourTermCoords_genOneCircuitAffine hc]
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  exact oaiRadical_smul (inv_ne_zero ha0_ne) _

/-- Unconditional exclusion of all 3 degree-1 vanishing-subsum lines for every `3x+d` 1-circuit. -/
theorem genOneCircuit_not_mem_diagLocus {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    genOneCircuitAffine d x n b ∉ fourTermDiagLocus := by
  have hnd := gen_one_circuit_four_term_nondegenerate hc
  have hcoords := fourTermCoords_genOneCircuitAffine hc
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  have hinv_ne : (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ ≠ 0 := inv_ne_zero ha0_ne
  rintro (h1 | h2 | h3)
  · have hz : (genOneCircuitTuple d x n b 0 : ℚ) + (genOneCircuitTuple d x n b 1 : ℚ) = 0 := by
      have c0 : (1 : ℚ) =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 0 : ℚ) :=
        congrFun hcoords 0
      have c1 : genOneCircuitAffine d x n b 0 =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 1 : ℚ) :=
        congrFun hcoords 1
      have : (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ *
          ((genOneCircuitTuple d x n b 0 : ℚ) + (genOneCircuitTuple d x n b 1 : ℚ)) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hinv_ne
    have hZ : genOneCircuitTuple d x n b 0 + genOneCircuitTuple d x n b 1 = 0 := by
      exact_mod_cast hz
    exact hnd.2.1 hZ
  · have hz : (genOneCircuitTuple d x n b 0 : ℚ) + (genOneCircuitTuple d x n b 2 : ℚ) = 0 := by
      have c0 : (1 : ℚ) =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 0 : ℚ) :=
        congrFun hcoords 0
      have c2 : genOneCircuitAffine d x n b 1 =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 2 : ℚ) :=
        congrFun hcoords 2
      have : (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ *
          ((genOneCircuitTuple d x n b 0 : ℚ) + (genOneCircuitTuple d x n b 2 : ℚ)) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hinv_ne
    have hZ : genOneCircuitTuple d x n b 0 + genOneCircuitTuple d x n b 2 = 0 := by
      exact_mod_cast hz
    exact hnd.2.2.1 hZ
  · have hsum : (genOneCircuitTuple d x n b 0 : ℚ) + (genOneCircuitTuple d x n b 1 : ℚ) +
        (genOneCircuitTuple d x n b 2 : ℚ) + (genOneCircuitTuple d x n b 3 : ℚ) = 0 := by
      dsimp [genOneCircuitTuple]; exact_mod_cast hnd.1
    have hz12 : (genOneCircuitTuple d x n b 1 : ℚ) +
        (genOneCircuitTuple d x n b 2 : ℚ) = 0 := by
      have c1 : genOneCircuitAffine d x n b 0 =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 1 : ℚ) :=
        congrFun hcoords 1
      have c2 : genOneCircuitAffine d x n b 1 =
          (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b 2 : ℚ) :=
        congrFun hcoords 2
      have : (genOneCircuitTuple d x n b 0 : ℚ)⁻¹ *
          ((genOneCircuitTuple d x n b 1 : ℚ) + (genOneCircuitTuple d x n b 2 : ℚ)) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hinv_ne
    have hz03 : genOneCircuitTuple d x n b 0 + genOneCircuitTuple d x n b 3 = 0 := by
      have hq : (genOneCircuitTuple d x n b 0 : ℚ) +
          (genOneCircuitTuple d x n b 3 : ℚ) = 0 := by
        linarith
      exact_mod_cast hq
    exact hnd.2.2.2 hz03

private lemma three_pow_mod2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma conic_case_k1_03 {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (genOneCircuitTuple d x n b 1) ^ 2 ≠
      4 * genOneCircuitTuple d x n b 0 * genOneCircuitTuple d x n b 3 := by
  intro heq
  dsimp [genOneCircuitTuple] at heq
  have hZ : ((3 ^ n * x : ℕ) : ℤ) ^ 2 =
      ((4 * (2 ^ (n + b) * x) * (d * 2 ^ n) : ℕ) : ℤ) := by
    push_cast at heq ⊢; linarith
  have hN : (3 ^ n * x) ^ 2 = 4 * (2 ^ (n + b) * x) * (d * 2 ^ n) := by exact_mod_cast hZ
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
  have hlhs_odd : ((3 ^ n * x) ^ 2) % 2 = 1 := by
    simp [sq, Nat.mul_mod, three_pow_mod2 n, hx_odd]
  have hrhs_even : (4 * (2 ^ (n + b) * x) * (d * 2 ^ n)) % 2 = 0 := by
    have : 2 ∣ 4 * (2 ^ (n + b) * x) * (d * 2 ^ n) :=
      ⟨2 * (2 ^ (n + b) * x) * (d * 2 ^ n), by ring⟩
    omega
  omega

private lemma conic_case_k2_03 {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (genOneCircuitTuple d x n b 2) ^ 2 ≠
      4 * genOneCircuitTuple d x n b 0 * genOneCircuitTuple d x n b 3 := by
  intro heq
  dsimp [genOneCircuitTuple] at heq
  have hZ : ((d * 3 ^ n : ℕ) : ℤ) ^ 2 =
      ((4 * (2 ^ (n + b) * x) * (d * 2 ^ n) : ℕ) : ℤ) := by
    push_cast at heq ⊢; linarith
  have hN : (d * 3 ^ n) ^ 2 = 4 * (2 ^ (n + b) * x) * (d * 2 ^ n) := by exact_mod_cast hZ
  have hlhs_odd : ((d * 3 ^ n) ^ 2) % 2 = 1 := by
    simp [sq, Nat.mul_mod, hc.hd, three_pow_mod2 n]
  have hrhs_even : (4 * (2 ^ (n + b) * x) * (d * 2 ^ n)) % 2 = 0 := by
    have : 2 ∣ 4 * (2 ^ (n + b) * x) * (d * 2 ^ n) :=
      ⟨2 * (2 ^ (n + b) * x) * (d * 2 ^ n), by ring⟩
    omega
  omega

private lemma conic_case_k0_12 {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (genOneCircuitTuple d x n b 0) ^ 2 ≠
      4 * genOneCircuitTuple d x n b 1 * genOneCircuitTuple d x n b 2 := by
  intro heq
  dsimp [genOneCircuitTuple] at heq
  have hZ : ((2 ^ (n + b) * x : ℕ) : ℤ) ^ 2 =
      ((4 * (3 ^ n * x) * (d * 3 ^ n) : ℕ) : ℤ) := by
    push_cast at heq ⊢; linarith
  have hN : (2 ^ (n + b) * x) ^ 2 = 4 * (3 ^ n * x) * (d * 3 ^ n) := by exact_mod_cast hZ
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
  have h2_split : 2 ^ (2 * (n + b)) = 4 * 2 ^ (2 * (n + b) - 2) := by
    have he : 2 * (n + b) = 2 + (2 * (n + b) - 2) := by have := hc.hn; have := hc.hb; omega
    conv_lhs => rw [he, pow_add]
    norm_num
  have hrew : 4 * (2 ^ (2 * (n + b) - 2) * x ^ 2) = 4 * (3 ^ n * x * (d * 3 ^ n)) := by
    have hpow : (2 ^ (n + b)) ^ 2 = 2 ^ (2 * (n + b)) := by rw [← pow_mul, mul_comm]
    calc
      4 * (2 ^ (2 * (n + b) - 2) * x ^ 2) = 2 ^ (2 * (n + b)) * x ^ 2 := by
        rw [h2_split]; ring
      _ = (2 ^ (n + b) * x) ^ 2 := by rw [mul_pow, hpow]
      _ = 4 * (3 ^ n * x) * (d * 3 ^ n) := hN
      _ = 4 * (3 ^ n * x * (d * 3 ^ n)) := by ring
  have hcan := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hrew
  have hlhs_even : (2 ^ (2 * (n + b) - 2) * x ^ 2) % 2 = 0 := by
    have hd2 : 2 ∣ 2 ^ (2 * (n + b) - 2) :=
      dvd_pow_self 2 (by have := hc.hn; have := hc.hb; omega)
    have : 2 ∣ 2 ^ (2 * (n + b) - 2) * x ^ 2 := dvd_mul_of_dvd_left hd2 _
    omega
  have hrhs_odd : (3 ^ n * x * (d * 3 ^ n)) % 2 = 1 := by
    simp [Nat.mul_mod, three_pow_mod2 n, hx_odd, hc.hd]
  omega

private lemma conic_case_k3_12 {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    (genOneCircuitTuple d x n b 3) ^ 2 ≠
      4 * genOneCircuitTuple d x n b 1 * genOneCircuitTuple d x n b 2 := by
  intro heq
  dsimp [genOneCircuitTuple] at heq
  have hZ : ((d * 2 ^ n : ℕ) : ℤ) ^ 2 =
      ((4 * (3 ^ n * x) * (d * 3 ^ n) : ℕ) : ℤ) := by
    push_cast at heq ⊢; linarith
  have hN : (d * 2 ^ n) ^ 2 = 4 * (3 ^ n * x) * (d * 3 ^ n) := by exact_mod_cast hZ
  by_cases hn1 : n = 1
  · subst hn1
    have h4d : (4 * d) * d = (4 * d) * (9 * x) := by
      have : (d * 2 ^ 1) ^ 2 = 4 * d * d := by ring
      have hr : 4 * (3 ^ 1 * x) * (d * 3 ^ 1) = 4 * d * (9 * x) := by ring
      linarith
    have hd_pos : 0 < d := by have := hc.hd; omega
    have hd_eq : d = 9 * x := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * d) h4d
    have hcyc := (gen_one_circuit_eq hc).2.2
    rw [hd_eq] at hcyc
    have hcyc' : x * (2 ^ (1 + b) - 3) = x * 9 := by
      simp only [pow_one] at hcyc
      linarith
    have hsub : 2 ^ (1 + b) - 3 = 9 := Nat.eq_of_mul_eq_mul_left hc.hx hcyc'
    have h2eq : 2 ^ (1 + b) = 12 := by omega
    have h3dvd : 3 ∣ 2 ^ (1 + b) := by rw [h2eq]; decide
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
    omega
  · have hn2 : 2 ≤ n := by have := hc.hn; omega
    have h2_split : 2 ^ (2 * n) = 4 * 2 ^ (2 * n - 2) := by
      have he : 2 * n = 2 + (2 * n - 2) := by omega
      conv_lhs => rw [he, pow_add]
      norm_num
    have hrew : 4 * (2 ^ (2 * n - 2) * d ^ 2) = 4 * (3 ^ n * x * (d * 3 ^ n)) := by
      have hpow : (2 ^ n) ^ 2 = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
      calc
        4 * (2 ^ (2 * n - 2) * d ^ 2) = 2 ^ (2 * n) * d ^ 2 := by rw [h2_split]; ring
        _ = (d * 2 ^ n) ^ 2 := by rw [mul_pow, hpow, mul_comm]
        _ = 4 * (3 ^ n * x) * (d * 3 ^ n) := hN
        _ = 4 * (3 ^ n * x * (d * 3 ^ n)) := by ring
    have hcan := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hrew
    have hlhs_even : (2 ^ (2 * n - 2) * d ^ 2) % 2 = 0 := by
      have hd2 : 2 ∣ 2 ^ (2 * n - 2) := dvd_pow_self 2 (by omega)
      have : 2 ∣ 2 ^ (2 * n - 2) * d ^ 2 := dvd_mul_of_dvd_left hd2 _
      omega
    have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
    have hrhs_odd : (3 ^ n * x * (d * 3 ^ n)) % 2 = 1 := by
      simp [Nat.mul_mod, three_pow_mod2 n, hx_odd, hc.hd]
    omega

private lemma sq_ne_four_mul_of_neg {u v w : ℤ} (h : v * w < 0) : u ^ 2 ≠ 4 * v * w := by
  intro heq
  have h1 : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

/-- Unconditional exclusion of all 12 degree-2 Browkin–Brzeziński / Vojta conics
`a_k^2 = 4 * a_i * a_j` for every generalized `3x+d` 1-circuit tuple. -/
theorem genOneCircuitTuple_no_conic12 {d x n b : ℕ} (hc : IsGenOneCircuit d x n b)
    (k i j : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    (genOneCircuitTuple d x n b k) ^ 2 ≠
      4 * genOneCircuitTuple d x n b i * genOneCircuitTuple d x n b j := by
  set a := genOneCircuitTuple d x n b
  have hd_pos : 0 < d := by have := hc.hd; omega
  have hx_pos : 0 < x := hc.hx
  have h0_pos : 0 < a 0 := by
    change (0 : ℤ) < (2 ^ (n + b) * x : ℕ)
    exact_mod_cast Nat.mul_pos (by positivity) hx_pos
  have h1_neg : a 1 < 0 := by
    change -((3 ^ n * x : ℕ) : ℤ) < 0
    have : 0 < 3 ^ n * x := Nat.mul_pos (by positivity) hx_pos
    omega
  have h2_neg : a 2 < 0 := by
    change -((d * 3 ^ n : ℕ) : ℤ) < 0
    have : 0 < d * 3 ^ n := Nat.mul_pos hd_pos (by positivity)
    omega
  have h3_pos : 0 < a 3 := by
    change (0 : ℤ) < (d * 2 ^ n : ℕ)
    exact_mod_cast Nat.mul_pos hd_pos (by positivity)
  have hswap : ∀ {p q : Fin 4},
      a k ^ 2 ≠ 4 * a p * a q → a k ^ 2 ≠ 4 * a q * a p := fun h heq =>
    h (by rw [heq]; ring)
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h0_pos h1_neg)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h0_pos h2_neg)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h1_neg h0_pos)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h2_neg h0_pos)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h1_neg h3_pos)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h2_neg h3_pos)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h3_pos h1_neg)
    | exact sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h3_pos h2_neg)
    | (fin_cases k <;> dsimp only at hki hkj ⊢ <;>
        first
        | exact absurd rfl hki
        | exact absurd rfl hkj
        | exact conic_case_k1_03 hc
        | exact conic_case_k2_03 hc
        | exact conic_case_k0_12 hc
        | exact conic_case_k3_12 hc
        | exact hswap (conic_case_k1_03 hc)
        | exact hswap (conic_case_k2_03 hc)
        | exact hswap (conic_case_k0_12 hc)
        | exact hswap (conic_case_k3_12 hc))

/-- Unconditional exclusion of all 12 degree-2 conics on the affine image
`genOneCircuitAffine d x n b`. -/
theorem genOneCircuit_not_mem_conic12Locus {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    genOneCircuitAffine d x n b ∉ fourTermConic12Locus := by
  rintro ⟨k, i, j, hki, hkj, hij, heq⟩
  rw [fourTermCoords_genOneCircuitAffine hc] at heq
  simp only [Pi.smul_apply, smul_eq_mul] at heq
  have ha0_ne : (genOneCircuitTuple d x n b 0 : ℚ) ≠ 0 := by
    exact_mod_cast genOneCircuitTuple_ne_zero hc 0
  have hmul := congrArg (fun q : ℚ => (genOneCircuitTuple d x n b 0 : ℚ) ^ 2 * q) heq
  have hl : (genOneCircuitTuple d x n b 0 : ℚ) ^ 2 *
      ((genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b k : ℚ)) ^ 2 =
      (genOneCircuitTuple d x n b k : ℚ) ^ 2 := by
    field_simp
  have hr : (genOneCircuitTuple d x n b 0 : ℚ) ^ 2 *
      (4 * ((genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b i : ℚ)) *
        ((genOneCircuitTuple d x n b 0 : ℚ)⁻¹ * (genOneCircuitTuple d x n b j : ℚ))) =
      4 * (genOneCircuitTuple d x n b i : ℚ) * (genOneCircuitTuple d x n b j : ℚ) := by
    field_simp
  rw [hl, hr] at hmul
  have hZ : (genOneCircuitTuple d x n b k) ^ 2 =
      4 * genOneCircuitTuple d x n b i * genOneCircuitTuple d x n b j := by
    exact_mod_cast hmul
  exact genOneCircuitTuple_no_conic12 hc k i j hki hkj hij hZ

/-! ## 4. Stage 1b Height/Radical Bounds and Conditional Theorems -/

private lemma genOneCircuitTuple_gcd_dvd {d x n b : ℕ} (_hc : IsGenOneCircuit d x n b) :
    (Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs ∣ d := by
  set g := (Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs
  have hg2 : g ∣ d * 3 ^ n := by
    have h1 := Finset.gcd_dvd (f := genOneCircuitTuple d x n b) (Finset.mem_univ (2 : Fin 4))
    have h2 : g ∣ (genOneCircuitTuple d x n b 2).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    change g ∣ (-((d * 3 ^ n : ℕ) : ℤ)).natAbs at h2
    rwa [Int.natAbs_neg, Int.natAbs_natCast] at h2
  have hg3 : g ∣ d * 2 ^ n := by
    have h1 := Finset.gcd_dvd (f := genOneCircuitTuple d x n b) (Finset.mem_univ (3 : Fin 4))
    have h2 : g ∣ (genOneCircuitTuple d x n b 3).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    change g ∣ ((d * 2 ^ n : ℕ) : ℤ).natAbs at h2
    rwa [Int.natAbs_natCast] at h2
  have hgd : g ∣ Nat.gcd (d * 3 ^ n) (d * 2 ^ n) := Nat.dvd_gcd hg2 hg3
  have hcop : Nat.Coprime (3 ^ n) (2 ^ n) := (by decide : Nat.Coprime 3 2).pow n n
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgd
  exact hgd

/-- Projective height lower bound for the affine image of any generalized `3x+d` 1-circuit. -/
theorem genOneCircuit_height_lb {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    ((n + b : ℕ) : ℝ) * Real.log 2 + Real.log (x : ℝ) - Real.log (d : ℝ) ≤
      oaiTupleHeight (fourTermCoords (genOneCircuitAffine d x n b)) := by
  rw [oaiTupleHeight_genOneCircuitAffine hc]
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hx_pos : 1 ≤ x := hc.hx
  have hht := oaiTupleHeight_int_ge (genOneCircuitTuple d x n b)
    (genOneCircuitTuple_ne_zero hc) 0
  have h0_val : (genOneCircuitTuple d x n b 0).natAbs = 2 ^ (n + b) * x := by
    change ((2 ^ (n + b) * x : ℕ) : ℤ).natAbs = 2 ^ (n + b) * x
    exact Int.natAbs_natCast _
  have hg_dvd := genOneCircuitTuple_gcd_dvd hc
  have hg_pos : 1 ≤ (Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs := by
    by_contra h0
    have hg0 : Finset.univ.gcd (genOneCircuitTuple d x n b) = 0 :=
      Int.natAbs_eq_zero.mp (by omega)
    exact genOneCircuitTuple_ne_zero hc 0
      ((Finset.gcd_eq_zero_iff.mp hg0) 0 (Finset.mem_univ _))
  have hg_le : ((Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hd_pos hg_dvd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hdiv : ((2 ^ (n + b) * x : ℕ) : ℝ) / (d : ℝ) ≤
      ((genOneCircuitTuple d x n b 0).natAbs : ℝ) /
        ((Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs : ℝ) := by
    rw [h0_val]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hg_le
  have hlog := Real.log_le_log (by positivity) hdiv
  rw [Real.log_div (by positivity) (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  linarith

/-- Radical upper bound for the affine image of any generalized `3x+d` 1-circuit. -/
theorem genOneCircuit_radical_ub {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    oaiRadical (fourTermCoords (genOneCircuitAffine d x n b)) ≤
      Real.log (6 * (d : ℝ)) + Real.log (x : ℝ) := by
  rw [oaiRadical_genOneCircuitAffine hc]
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hx_pos : 1 ≤ x := hc.hx
  have hsupp : ∀ i : Fin 4, ∀ p : ℕ, p.Prime →
      p ∣ (genOneCircuitTuple d x n b i).natAbs → p ∣ 6 * d * x := by
    intro i p hp hdvd
    have h2 : 2 ∣ 6 * d * x := ⟨3 * d * x, by ring⟩
    have h3 : 3 ∣ 6 * d * x := ⟨2 * d * x, by ring⟩
    have hd : d ∣ 6 * d * x := ⟨6 * x, by ring⟩
    have hx : x ∣ 6 * d * x := ⟨6 * d, by ring⟩
    fin_cases i
    · change p ∣ ((2 ^ (n + b) * x : ℕ) : ℤ).natAbs at hdvd
      rw [Int.natAbs_natCast] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact (hp.dvd_of_dvd_pow h).trans h2
      · exact h.trans hx
    · change p ∣ (-((3 ^ n * x : ℕ) : ℤ)).natAbs at hdvd
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact (hp.dvd_of_dvd_pow h).trans h3
      · exact h.trans hx
    · change p ∣ (-((d * 3 ^ n : ℕ) : ℤ)).natAbs at hdvd
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact h.trans hd
      · exact (hp.dvd_of_dvd_pow h).trans h3
    · change p ∣ ((d * 2 ^ n : ℕ) : ℤ).natAbs at hdvd
      rw [Int.natAbs_natCast] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact h.trans hd
      · exact (hp.dvd_of_dvd_pow h).trans h2
  have hM_pos : 1 ≤ 6 * d * x := Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx_pos
  have h1 := oaiRadical_int_le_log_rad (genOneCircuitTuple d x n b)
    (genOneCircuitTuple_ne_zero hc) hM_pos hsupp
  have h2 : (abcRadical (6 * d * x) : ℝ) ≤ (6 * d * x : ℝ) := by
    exact_mod_cast abcRadical_le_self hM_pos
  have h3 := Real.log_le_log (by exact_mod_cast abcRadical_pos (n := 6 * d * x)) h2
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  linarith

/-- Baker-free explicit length bound for generalized `3x+d` 1-circuits lying in any set `S`
satisfying `FourTermEstimate c S` with `1 < c < 2`. -/
theorem gen_one_circuit_bound_of_fourTerm_outside_set {c : ℝ} {S : Set (Fin 2 → ℚ)}
    (hc_lo : 1 < c) (hc_hi : c < 2) (hest : FourTermEstimate c S) :
    ∃ C : ℝ, ∀ {d x n b : ℕ} (_hcyc : IsGenOneCircuit d x n b),
      genOneCircuitAffine d x n b ∈ S →
        ((n + b : ℕ) : ℝ) < (2 * c * Real.log (d : ℝ) + c * Real.log 6 + C) /
          ((2 - c) * Real.log 2) := by
  obtain ⟨C, hC⟩ := hest
  refine ⟨C, ?_⟩
  intro d x n b hcyc hmem
  have hd_pos : 1 ≤ d := by have := hcyc.hd; omega
  have hx_pos : 1 ≤ x := hcyc.hx
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain := hC (genOneCircuitAffine d x n b)
    (fourTermOpenU_genOneCircuitAffine hcyc) hmem
  have hlb := genOneCircuit_height_lb hcyc
  have hub := genOneCircuit_radical_ub hcyc
  have hx_lt : Real.log (x : ℝ) < Real.log (d : ℝ) + ((n + b : ℕ) : ℝ) * Real.log 2 := by
    have h := gen_mcycle_min_lt_two_pow (isGenMCycle_of_oneCircuit hcyc) hx_pos (fun _ => le_rfl)
    have hL : mCycleLen (fun _ : Fin 1 => n) (fun _ : Fin 1 => b) = n + b := by
      simp [mCycleLen]
    rw [hL] at h
    have hlog := Real.log_lt_log hxR h
    have h1d : (1 * (d : ℝ)) = (d : ℝ) := one_mul _
    rw [Nat.cast_one, h1d,
      Real.log_mul hdR.ne' (pow_ne_zero (n + b) (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_pow] at hlog
    exact hlog
  have h6d : Real.log (6 * (d : ℝ)) = Real.log 6 + Real.log (d : ℝ) :=
    Real.log_mul (by norm_num) hdR.ne'
  have hcmul : c * oaiRadical (fourTermCoords (genOneCircuitAffine d x n b)) ≤
      c * (Real.log (6 * (d : ℝ)) + Real.log (x : ℝ)) :=
    mul_le_mul_of_nonneg_left hub (by linarith)
  rw [h6d] at hcmul
  have hcx : (c - 1) * Real.log (x : ℝ) <
      (c - 1) * (Real.log (d : ℝ) + ((n + b : ℕ) : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hx_lt (by linarith)
  rw [lt_div_iff₀ (mul_pos (by linarith) hlog2)]
  linarith

/-! ### Cubic Obstruction: Vacuity Negative Control for `c < 3` -/

private def cubicCounterTuple (k : ℕ) : Fin 4 → ℤ :=
  ![1, ((2 ^ k - 1 : ℕ) ^ 3 : ℤ), -((2 ^ (3 * k) : ℕ) : ℤ),
    (3 * 2 ^ k * (2 ^ k - 1) : ℕ)]

private def cubicCounterAffine (k : ℕ) : Fin 2 → ℚ :=
  ![(((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ), -(((2 ^ (3 * k) : ℕ) : ℤ) : ℚ)]

private lemma cubicCounterTuple_sum_zero (k : ℕ) :
    cubicCounterTuple k 0 + cubicCounterTuple k 1 +
      cubicCounterTuple k 2 + cubicCounterTuple k 3 = 0 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h3 : ((2 : ℤ) ^ k) ^ 3 = (2 : ℤ) ^ (3 * k) := by rw [← pow_mul, mul_comm]
  dsimp [cubicCounterTuple]
  zify [h1]
  rw [← h3]
  ring

private lemma fourTermCoords_cubicCounterAffine (k : ℕ) :
    fourTermCoords (cubicCounterAffine k) =
      fun i : Fin 4 => (cubicCounterTuple k i : ℚ) := by
  have hsum : (cubicCounterTuple k 0 : ℚ) + (cubicCounterTuple k 1 : ℚ) +
      (cubicCounterTuple k 2 : ℚ) + (cubicCounterTuple k 3 : ℚ) = 0 := by
    exact_mod_cast cubicCounterTuple_sum_zero k
  funext i
  fin_cases i
  · change (1 : ℚ) = (1 : ℤ)
    norm_num
  · change (((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ) = (((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ)
    rfl
  · change -(((2 ^ (3 * k) : ℕ) : ℤ) : ℚ) = -(((2 ^ (3 * k) : ℕ) : ℤ) : ℚ)
    rfl
  · change -1 - (((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ) - -(((2 ^ (3 * k) : ℕ) : ℤ) : ℚ) =
      ((3 * 2 ^ k * (2 ^ k - 1) : ℕ) : ℚ)
    dsimp [cubicCounterTuple] at hsum
    push_cast at hsum ⊢
    linarith

private lemma cubicCounterTuple_ne_zero {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    cubicCounterTuple k i ≠ 0 := by
  have ht : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  fin_cases i
  · change (1 : ℤ) ≠ 0; norm_num
  · change ((2 ^ k - 1 : ℕ) ^ 3 : ℤ) ≠ 0
    have : 0 < (2 ^ k - 1 : ℕ) ^ 3 := pow_pos (by omega) 3
    exact_mod_cast this.ne'
  · change -((2 ^ (3 * k) : ℕ) : ℤ) ≠ 0
    have : 0 < 2 ^ (3 * k) := by positivity
    omega
  · change ((3 * 2 ^ k * (2 ^ k - 1) : ℕ) : ℤ) ≠ 0
    have : 0 < 3 * 2 ^ k * (2 ^ k - 1) := by
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by positivity)) (by omega)
    exact_mod_cast this.ne'

private lemma cubicCounter_not_mem_diagLocus {k : ℕ} (hk : 1 ≤ k) :
    cubicCounterAffine k ∉ fourTermDiagLocus := by
  have ht : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h1 : 1 ≤ 2 ^ k := by omega
  have h3 : (2 ^ k) ^ 3 = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  rintro (hd1 | hd2 | hd3)
  · dsimp [cubicCounterAffine] at hd1
    have hpos : (0 : ℚ) < (((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ) := by
      have : 0 < (2 ^ k - 1 : ℕ) ^ 3 := pow_pos (by omega) 3
      exact_mod_cast this
    linarith
  · dsimp [cubicCounterAffine] at hd2
    have hgt : (1 : ℚ) < ((2 ^ (3 * k) : ℕ) : ℚ) := by
      have hpow : 1 < (2 ^ k) ^ 3 := one_lt_pow₀ (by omega : 1 < 2 ^ k) (by decide : 3 ≠ 0)
      rw [h3] at hpow
      exact_mod_cast hpow
    push_cast at hd2 hgt
    linarith
  · dsimp [cubicCounterAffine] at hd3
    have hlt : (2 ^ k - 1 : ℕ) ^ 3 < 2 ^ (3 * k) := by
      rw [← h3]
      exact Nat.pow_lt_pow_left (by omega : 2 ^ k - 1 < 2 ^ k) (by decide)
    have hltQ : (((2 ^ k - 1 : ℕ) ^ 3 : ℤ) : ℚ) < ((2 ^ (3 * k) : ℕ) : ℚ) := by
      exact_mod_cast hlt
    push_cast at hd3 hltQ
    linarith

private lemma cubicCounter_not_mem_conic12Locus {k : ℕ} (hk : 4 ≤ k) :
    cubicCounterAffine k ∉ fourTermConic12Locus := by
  rintro ⟨m, i, j, hmi, hmj, hij, heq⟩
  rw [fourTermCoords_cubicCounterAffine k] at heq
  dsimp only at heq
  set a := cubicCounterTuple k
  have hZ : a m ^ 2 = 4 * a i * a j := by exact_mod_cast heq
  have ht16_nat : 16 ≤ 2 ^ k := by
    have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using h
  set t : ℤ := (2 : ℤ) ^ k
  have ht16 : 16 ≤ t := by
    dsimp [t]; exact_mod_cast ht16_nat
  have hsub : ((2 ^ k - 1 : ℕ) : ℤ) = t - 1 := by
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
    push_cast; rfl
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = (t - 1) ^ 3 := by
    dsimp [a, cubicCounterTuple]
    rw [show ((2 ^ k - 1 : ℕ) ^ 3 : ℤ) = ((2 ^ k - 1 : ℕ) : ℤ) ^ 3 by norm_cast, hsub]
  have ha2 : a 2 = -(t ^ 3) := by
    dsimp [a, cubicCounterTuple, t]
    rw [← pow_mul, mul_comm]
  have ha3 : a 3 = 3 * t * (t - 1) := by
    dsimp [a, cubicCounterTuple]
    rw [hsub]
  have htm1_pos : 0 < t - 1 := by linarith
  have h0_pos : 0 < a 0 := by rw [ha0]; norm_num
  have h1_pos : 0 < a 1 := by rw [ha1]; exact pow_pos htm1_pos 3
  have h2_neg : a 2 < 0 := by rw [ha2]; exact neg_lt_zero.mpr (pow_pos (by linarith : 0 < t) 3)
  have h3_pos : 0 < a 3 := by rw [ha3]; nlinarith
  have hswap : ∀ {p q : Fin 4},
      a m ^ 2 ≠ 4 * a p * a q → a m ^ 2 ≠ 4 * a q * a p :=
    fun h h' => h (by rw [h']; ring)
  have c2_01 : a 2 ^ 2 ≠ 4 * a 0 * a 1 := by
    rw [ha2, ha0, ha1]; intro h; nlinarith [sq_nonneg (t ^ 2)]
  have c3_01 : a 3 ^ 2 ≠ 4 * a 0 * a 1 := by
    rw [ha3, ha0, ha1]; intro h
    have hpos : 0 < (t - 1) ^ 2 := pow_pos htm1_pos 2
    have h2 : (t - 1) ^ 2 * (9 * t ^ 2 - 4 * (t - 1)) = 0 := by linarith
    have h3' : 9 * t ^ 2 - 4 * (t - 1) = 0 := (mul_eq_zero.mp h2).resolve_left hpos.ne'
    nlinarith
  have c1_03 : a 1 ^ 2 ≠ 4 * a 0 * a 3 := by
    rw [ha1, ha0, ha3]; intro h
    have h2 : (t - 1) * ((t - 1) ^ 5 - 12 * t) = 0 := by linarith
    have h3' : (t - 1) ^ 5 - 12 * t = 0 := (mul_eq_zero.mp h2).resolve_left htm1_pos.ne'
    have h4 : (15 : ℤ) ^ 4 * (t - 1) ≤ (t - 1) ^ 5 := by
      have hp : (15 : ℤ) ^ 4 ≤ (t - 1) ^ 4 := by nlinarith
      nlinarith
    nlinarith
  have c2_03 : a 2 ^ 2 ≠ 4 * a 0 * a 3 := by
    rw [ha2, ha0, ha3]; intro h
    have h4 : (16 : ℤ) ^ 4 * t ^ 2 ≤ t ^ 6 := by
      have hp : (16 : ℤ) ^ 4 ≤ t ^ 4 := by nlinarith
      nlinarith
    nlinarith
  have c0_13 : a 0 ^ 2 ≠ 4 * a 1 * a 3 := by
    rw [ha0, ha1, ha3]; intro h; nlinarith [sq_nonneg (t - 1)]
  have c2_13 : a 2 ^ 2 ≠ 4 * a 1 * a 3 := by
    rw [ha2, ha1, ha3]; intro h
    have h1 : t ^ 6 = 12 * t * (t - 1) ^ 4 := by linarith
    have hlt : 12 * t * (t - 1) ^ 4 < t ^ 6 := by
      have hpos : 0 < t * (t - 1) ^ 4 := mul_pos (by linarith) (pow_pos htm1_pos 4)
      have h12 : 12 * t * (t - 1) ^ 4 < t ^ 2 * (t - 1) ^ 4 := by nlinarith
      have hp : (t - 1) ^ 4 < t ^ 4 :=
        pow_lt_pow_left₀ (by linarith) htm1_pos.le (by decide)
      have hmul : t ^ 2 * (t - 1) ^ 4 < t ^ 2 * t ^ 4 := by
        nlinarith [sq_pos_of_pos (by linarith : 0 < t)]
      nlinarith
    linarith
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h0_pos h2_neg))
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h1_pos h2_neg))
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_pos_of_neg h3_pos h2_neg))
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h2_neg h0_pos))
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h2_neg h1_pos))
    | exact absurd hZ (sq_ne_four_mul_of_neg (mul_neg_of_neg_of_pos h2_neg h3_pos))
    | (fin_cases m <;> dsimp only at hmi hmj ⊢ <;>
        first
        | exact absurd rfl hmi
        | exact absurd rfl hmj
        | exact absurd hZ c2_01
        | exact absurd hZ c3_01
        | exact absurd hZ c1_03
        | exact absurd hZ c2_03
        | exact absurd hZ c0_13
        | exact absurd hZ c2_13
        | exact absurd hZ (hswap c2_01)
        | exact absurd hZ (hswap c3_01)
        | exact absurd hZ (hswap c1_03)
        | exact absurd hZ (hswap c2_03)
        | exact absurd hZ (hswap c0_13)
        | exact absurd hZ (hswap c2_13))

/-- **Vacuity negative control**: for every `c < 3`,
`FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ` is false over `ℚ`,
witnessed by the cubic rational family `a(k) = (1, (2^k - 1)^3, -2^(3k), 3 * 2^k * (2^k - 1))`
lying on `1 + (t - 1)^3 - t^3 + 3t(t - 1) = 0`. -/
theorem fourTermEstimate_outside_diag_conic12_false_of_lt_three {c : ℝ} (hc_lt : c < 3) :
    ¬ FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ := by
  rintro ⟨C, hC⟩
  set c' : ℝ := max c 0
  have hc'_nn : 0 ≤ c' := le_max_right _ _
  have hc'_lt : c' < 3 := max_lt hc_lt (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (3 - c') * Real.log 2 := mul_pos (by linarith) hlog2
  let k : ℕ := max 4 (Nat.ceil ((c' * Real.log 6 + C) / ((3 - c') * Real.log 2)) + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hopen : fourTermOpenU (cubicCounterAffine k) := by
    intro i
    rw [fourTermCoords_cubicCounterAffine k]
    dsimp only
    exact_mod_cast cubicCounterTuple_ne_zero hk1 i
  have hmem : cubicCounterAffine k ∈ (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ := by
    rintro (hd | hcon)
    · exact cubicCounter_not_mem_diagLocus hk1 hd
    · exact cubicCounter_not_mem_conic12Locus hk4 hcon
  have hest := hC (cubicCounterAffine k) hopen hmem
  rw [fourTermCoords_cubicCounterAffine k] at hest
  -- Height lower bound: (3 * k) * log 2 ≤ oaiTupleHeight
  have hgcd1 : (Finset.univ.gcd (cubicCounterTuple k)).natAbs = 1 := by
    have h1 := Finset.gcd_dvd (f := cubicCounterTuple k) (Finset.mem_univ (0 : Fin 4))
    have h2 : (Finset.univ.gcd (cubicCounterTuple k)).natAbs ∣ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa [cubicCounterTuple] using this
    exact Nat.dvd_one.mp h2
  have hht_lb : (3 * k : ℝ) * Real.log 2 ≤
      oaiTupleHeight (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) := by
    have h := oaiTupleHeight_int_ge (cubicCounterTuple k) (cubicCounterTuple_ne_zero hk1) 2
    have h2_val : (cubicCounterTuple k 2).natAbs = 2 ^ (3 * k) := by
      change (-((2 ^ (3 * k) : ℕ) : ℤ)).natAbs = 2 ^ (3 * k)
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    dsimp only at h
    rw [h2_val, hgcd1, Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    push_cast at h ⊢
    linarith
  -- Radical upper bound: oaiRadical ≤ log 6 + k * log 2
  have hM_pos : 1 ≤ 6 * (2 ^ k - 1) := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hsupp : ∀ i : Fin 4, ∀ p : ℕ, p.Prime →
      p ∣ (cubicCounterTuple k i).natAbs → p ∣ 6 * (2 ^ k - 1) := by
    intro i p hp hdvd
    have h2d : 2 ∣ 6 * (2 ^ k - 1) := ⟨3 * (2 ^ k - 1), by ring⟩
    have h3d : 3 ∣ 6 * (2 ^ k - 1) := ⟨2 * (2 ^ k - 1), by ring⟩
    have htd : (2 ^ k - 1) ∣ 6 * (2 ^ k - 1) := ⟨6, by ring⟩
    fin_cases i
    · change p ∣ (1 : ℤ).natAbs at hdvd
      norm_num at hdvd
      exact absurd hdvd hp.ne_one
    · change p ∣ ((2 ^ k - 1 : ℕ) ^ 3 : ℤ).natAbs at hdvd
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hdvd
      exact (hp.dvd_of_dvd_pow hdvd).trans htd
    · change p ∣ (-((2 ^ (3 * k) : ℕ) : ℤ)).natAbs at hdvd
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
      exact (hp.dvd_of_dvd_pow hdvd).trans h2d
    · change p ∣ ((3 * 2 ^ k * (2 ^ k - 1) : ℕ) : ℤ).natAbs at hdvd
      rw [Int.natAbs_natCast] at hdvd
      rcases hp.dvd_mul.mp hdvd with h32 | htm
      · rcases hp.dvd_mul.mp h32 with h3' | h2'
        · exact h3'.trans h3d
        · exact (hp.dvd_of_dvd_pow h2').trans h2d
      · exact htm.trans htd
  have hrad_ub : oaiRadical (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) ≤
      Real.log 6 + (k : ℝ) * Real.log 2 := by
    have hr1 := oaiRadical_int_le_log_rad (cubicCounterTuple k)
      (cubicCounterTuple_ne_zero hk1) hM_pos hsupp
    have hr2 : (abcRadical (6 * (2 ^ k - 1)) : ℝ) ≤ (6 * (2 ^ k : ℕ) : ℝ) := by
      have ha : abcRadical (6 * (2 ^ k - 1)) ≤ 6 * (2 ^ k - 1) := abcRadical_le_self hM_pos
      have hb : 6 * (2 ^ k - 1) ≤ 6 * 2 ^ k := Nat.mul_le_mul_left 6 (Nat.sub_le _ _)
      exact_mod_cast le_trans ha hb
    have hr3 := Real.log_le_log (by exact_mod_cast abcRadical_pos (n := 6 * (2 ^ k - 1))) hr2
    rw [Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow] at hr3
    linarith
  have hrad_nn : 0 ≤ oaiRadical (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) :=
    oaiRadical_nonneg _
  have hc_le : c * oaiRadical (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) ≤
      c' * oaiRadical (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) hrad_nn
  have hc'_mul : c' * oaiRadical (fun i : Fin 4 => (cubicCounterTuple k i : ℚ)) ≤
      c' * (Real.log 6 + (k : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hrad_ub hc'_nn
  have hk_big : (c' * Real.log 6 + C) / ((3 - c') * Real.log 2) < (k : ℝ) := by
    have hceil := Nat.le_ceil ((c' * Real.log 6 + C) / ((3 - c') * Real.log 2))
    have hkle : Nat.ceil ((c' * Real.log 6 + C) / ((3 - c') * Real.log 2)) + 1 ≤ k :=
      le_max_right _ _
    have hkR : ((Nat.ceil ((c' * Real.log 6 + C) / ((3 - c') * Real.log 2)) : ℕ) : ℝ) + 1 ≤
        (k : ℝ) := by
      exact_mod_cast hkle
    linarith
  have hcontr : c' * Real.log 6 + C < (k : ℝ) * ((3 - c') * Real.log 2) :=
    (div_lt_iff₀ hden).mp hk_big
  linarith

/-- Baker-free explicit length bound for generalized `3x+d` 1-circuits under
`FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ` (`1 < c < 2`)
and explicit avoidance of the remaining higher-degree exceptional set `E_hi`. -/
theorem gen_one_circuit_bound_of_fourTerm_outside_diag_conic12_and_hi {c : ℝ}
    {E_hi : Set (Fin 2 → ℚ)} (hc_lo : 1 < c) (hc_hi : c < 2)
    (hest : FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ) :
    ∃ C : ℝ, ∀ {d x n b : ℕ}, IsGenOneCircuit d x n b →
      genOneCircuitAffine d x n b ∉ E_hi →
        ((n + b : ℕ) : ℝ) < (2 * c * Real.log (d : ℝ) + c * Real.log 6 + C) /
          ((2 - c) * Real.log 2) := by
  obtain ⟨C, hC⟩ := gen_one_circuit_bound_of_fourTerm_outside_set hc_lo hc_hi hest
  refine ⟨C, fun hcyc hnot_hi => hC hcyc ?_⟩
  rintro ((hd | hcon) | hhi)
  · exact genOneCircuit_not_mem_diagLocus hcyc hd
  · exact genOneCircuit_not_mem_conic12Locus hcyc hcon
  · exact hnot_hi hhi

/-- Explicit length bound for **all** generalized `3x+d` 1-circuits (`2 ≤ n`) valid for **all**
`c > 1` (including `c = 4`, where Brownawell–Masser proves `exceptional 4 = fourTermDiagLocus`),
combining `FourTermEstimate c fourTermDiagLocusᶜ` with `BakerLog23Bound C_B D`. -/
theorem gen_one_circuit_bound_of_fourTerm_diag_and_baker {c C_B : ℝ} {D : ℕ}
    (hc_lo : 1 < c) (hCB : 0 < C_B)
    (hest : FourTermEstimate c fourTermDiagLocusᶜ)
    (hbaker : BakerLog23Bound C_B D) :
    ∃ C : ℝ, ∀ {d x n b : ℕ}, IsGenOneCircuit d x n b → 2 ≤ n →
      ((n + b : ℕ) : ℝ) * Real.log 2 <
        (c - 1) * (D : ℝ) * Real.log (n : ℝ) +
        (c - 1) * Real.log ((d : ℝ) / C_B) +
        c * Real.log (6 * (d : ℝ)) + Real.log (d : ℝ) + C := by
  obtain ⟨C, hC⟩ := hest
  refine ⟨C, ?_⟩
  intro d x n b hcyc hn2
  have hd_pos : 1 ≤ d := by have := hcyc.hd; omega
  have hx_pos : 1 ≤ x := hcyc.hx
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmain := hC (genOneCircuitAffine d x n b)
    (fourTermOpenU_genOneCircuitAffine hcyc) (genOneCircuit_not_mem_diagLocus hcyc)
  have hlb := genOneCircuit_height_lb hcyc
  have hub := genOneCircuit_radical_ub hcyc
  have hx_baker : (x : ℝ) < (d : ℝ) * (n : ℝ) ^ D / C_B := by
    have h := gen_mcycle_min_lt_baker_poly (isGenMCycle_of_oneCircuit hcyc) hCB hbaker
      (by simpa [mCycleOddSteps] using hn2) hx_pos (fun _ => le_rfl)
    simpa [mCycleOddSteps] using h
  have hlogx :
      Real.log (x : ℝ) < Real.log ((d : ℝ) / C_B) + (D : ℝ) * Real.log (n : ℝ) := by
    have h1 : (x : ℝ) < ((d : ℝ) / C_B) * (n : ℝ) ^ D := by
      have : (d : ℝ) * (n : ℝ) ^ D / C_B = ((d : ℝ) / C_B) * (n : ℝ) ^ D := by ring
      linarith
    have hlog := Real.log_lt_log hxR h1
    rw [Real.log_mul (by positivity) (pow_ne_zero D hnR.ne'), Real.log_pow] at hlog
    exact hlog
  have hcmul : c * oaiRadical (fourTermCoords (genOneCircuitAffine d x n b)) ≤
      c * (Real.log (6 * (d : ℝ)) + Real.log (x : ℝ)) :=
    mul_le_mul_of_nonneg_left hub (by linarith)
  have hcx := mul_lt_mul_of_pos_left hlogx (by linarith : 0 < c - 1)
  linarith

/-- Standard Collatz (`3x+1`) specialization at `c = 4` (Brownawell–Masser regime):
`FourTermEstimate 4 fourTermDiagLocusᶜ` + `BakerLog23Bound C_B D` unconditionally bounds
every compressed 1-circuit with `2 ≤ a`. -/
theorem steiner_one_circuit_bound_of_fourTerm_c4_and_baker {C_B : ℝ} {D : ℕ}
    (hCB : 0 < C_B)
    (hest : FourTermEstimate 4 fourTermDiagLocusᶜ)
    (hbaker : BakerLog23Bound C_B D) :
    ∃ C : ℝ, ∀ {x a b : ℕ}, IsOneCircuit x a b → 2 ≤ a →
      ((a + b : ℕ) : ℝ) * Real.log 2 <
        3 * (D : ℝ) * Real.log (a : ℝ) +
        3 * Real.log (1 / C_B) + 4 * Real.log 6 + C := by
  obtain ⟨C, hC⟩ := gen_one_circuit_bound_of_fourTerm_diag_and_baker
    (c := 4) (by norm_num) hCB hest hbaker
  refine ⟨C, fun hc ha2 => ?_⟩
  have h := hC (isGenOneCircuit_one_iff.mpr hc) ha2
  rw [one_div, Real.log_inv]
  push_cast at h ⊢
  norm_num at h
  linarith

end CollatzLab
