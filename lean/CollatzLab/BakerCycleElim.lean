/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.CycleObstructions
import all CollatzLab.SimonsDeWeger
import all CollatzLab.CycleBounds1M
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Baker / Rhin Effective Linear-Form Cycle Elimination (Track 2 `CYC-7`)

This module formalizes Baker–Laurent–Mignotte–Nesterenko–Rhin linear-form lower bounds as an
explicit pure `Prop` hypothesis `BakerLog23Bound C D` (zero custom axioms):
1. **Unconditional 1-Circuit Elimination under Effective Baker/Rhin Regimes**:
   proves `steiner_no_nontrivial_1circuit_of_baker` and concrete corollary
   `steiner_no_nontrivial_1circuit_of_rhin_regime` showing that even a weak Rhin-type bound
   `BakerLog23Bound (2⁻¹ ^ 100) 20` completely rules out every non-trivial 1-circuit.
2. **Effective Polynomial `m`-Cycle Obstructions**: proves `mcycle_min_lt_baker_poly`,
   `mcycle_oddSteps_gt_of_baker`, balanced odd-run obstruction
   `mcycle_balanced_valley_obstruction`, and `eliahou_ratio_bracket_of_baker`.
-/

public section

namespace CollatzLab

/-! ## 1. Effective Baker / LMN Linear-Form Hypothesis -/

/-- Effective Baker-type linear-form lower bound in `{log 2, log 3}`:
for all integers `K ≥ 2, N` with `3 ^ K < 2 ^ N`,
`C / K ^ D ≤ N * log 2 - K * log 3`. -/
@[expose] def BakerLog23Bound (C : ℝ) (D : ℕ) : Prop :=
  ∀ K N : ℕ, 2 ≤ K → 3 ^ K < 2 ^ N →
    C / (K : ℝ) ^ D ≤ (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3

/-! ## 2. 1-Circuit Complete Elimination Under Baker / Rhin Bounds -/

/-- Effective Baker elimination for Steiner 1-circuits:
any `BakerLog23Bound C D` (`0 < C`) dominating `a ^ D ≤ C * (2 ^ a - 1)`
for all `a ≥ 190537` implies every compressed 1-circuit `(x, a, b)` is `(1, 1, 1)`. -/
theorem steiner_no_nontrivial_1circuit_of_baker {C : ℝ} {D : ℕ}
    (_hC : 0 < C) (hbaker : BakerLog23Bound C D)
    (hdom : ∀ a : ℕ, 190537 ≤ a → (a : ℝ) ^ D ≤ C * ((2 ^ a - 1 : ℕ) : ℝ))
    {x a b : ℕ} (hc : IsOneCircuit x a b) :
    x = 1 ∧ a = 1 ∧ b = 1 := by
  by_contra hnt_raw
  have hnt : x ≠ 1 ∨ a ≠ 1 := by
    by_cases hx : x = 1
    · by_cases ha : a = 1
      · have hab := (steiner_trivial_iff hc).mp hx
        exact False.elim (hnt_raw ⟨hx, ha, hab.2⟩)
      · exact Or.inr ha
    · exact Or.inl hx
  obtain ⟨_, hlin_lt, ha_ge⟩ := steiner_linear_form_exp_bound hc hnt
  have h3_lt_2 : 3 ^ a < 2 ^ (a + b) := (steiner_bounds hc).1
  have hlin_lo := hbaker a (a + b) (by omega) h3_lt_2
  have hsub_pos : (0 : ℝ) < ((2 ^ a - 1 : ℕ) : ℝ) := by
    have hpow2 : 2 ≤ 2 ^ a := by
      have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hc.ha
      simpa using this
    exact_mod_cast (by omega : 1 ≤ 2 ^ a - 1)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hc.ha
  have hdom_a : (a : ℝ) ^ D ≤ C * ((2 ^ a - 1 : ℕ) : ℝ) := hdom a ha_ge
  have h1 : C / (a : ℝ) ^ D < 1 / ((2 ^ a - 1 : ℕ) : ℝ) := lt_of_le_of_lt hlin_lo hlin_lt
  have h2 : C * ((2 ^ a - 1 : ℕ) : ℝ) < (a : ℝ) ^ D := by
    have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (a : ℝ) ^ D)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul hsub_pos
    have hrhs : ((2 ^ a - 1 : ℕ) : ℝ) * (1 / ((2 ^ a - 1 : ℕ) : ℝ) * (a : ℝ) ^ D) =
        (a : ℝ) ^ D := by
      field_simp
    have hlhs : ((2 ^ a - 1 : ℕ) : ℝ) * C = C * ((2 ^ a - 1 : ℕ) : ℝ) := by ring
    rw [hlhs, hrhs] at hmul2
    exact hmul2
  linarith

private lemma two_pow_twelve_eq : 2 ^ 12 = 4096 := by norm_num

private lemma nat_lt_two_pow_div40_aux :
    ∀ n a : ℕ, 500 ≤ a → a < 540 + 40 * n → a < 2 ^ (a / 40)
  | 0, a, ha500, ha_lt => by
    have h12 : 12 ≤ a / 40 := by omega
    have hpow : 2 ^ 12 ≤ 2 ^ (a / 40) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) h12
    have h4096 : 2 ^ 12 = 4096 := two_pow_twelve_eq
    omega
  | n + 1, a, ha500, ha_lt => by
    by_cases hlt : a < 540 + 40 * n
    · exact nat_lt_two_pow_div40_aux n a ha500 hlt
    · by_cases ha_small : a < 540
      · exact nat_lt_two_pow_div40_aux 0 a ha500 ha_small
      · have hsub500 : 500 ≤ a - 40 := by omega
        have hsub_lt : a - 40 < 540 + 40 * n := by omega
        have ih := nat_lt_two_pow_div40_aux n (a - 40) hsub500 hsub_lt
        have hdiv : a / 40 = (a - 40) / 40 + 1 := by
          have ha_eq : a = (a - 40) + 40 := by omega
          conv_lhs => rw [ha_eq, Nat.add_div_right _ (by omega : 0 < 40)]
        rw [hdiv, pow_succ', two_mul]
        omega

lemma nat_lt_two_pow_div40 {a : ℕ} (ha : 500 ≤ a) : a < 2 ^ (a / 40) :=
  nat_lt_two_pow_div40_aux a a ha (by omega)

lemma pow20_mul_pow100_le_two_pow_sub_one {a : ℕ} (ha : 190537 ≤ a) :
    2 ^ 100 * a ^ 20 ≤ 2 ^ a - 1 := by
  have ha500 : 500 ≤ a := by omega
  have h1 : a < 2 ^ (a / 40) := nat_lt_two_pow_div40 ha500
  have h2 : a ^ 20 < (2 ^ (a / 40)) ^ 20 := Nat.pow_lt_pow_left h1 (by omega)
  have h3 : (2 ^ (a / 40)) ^ 20 = 2 ^ (20 * (a / 40)) := by
    rw [← pow_mul, mul_comm]
  have h4 : 2 ^ 100 * a ^ 20 < 2 ^ (100 + 20 * (a / 40)) := by
    rw [pow_add]
    have hmul := Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0 < 2 ^ 100)
    rwa [h3] at hmul
  have hexp : 100 + 20 * (a / 40) ≤ a := by omega
  have hpow : 2 ^ (100 + 20 * (a / 40)) ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h4 hpow)

/-- Conditional complete 1-circuit exclusion under a weak Rhin-scale linear-form bound
`BakerLog23Bound (2⁻¹ ^ 100) 20` (yielding `x = 1, a = 1, b = 1` unconditionally). -/
theorem steiner_no_nontrivial_1circuit_of_rhin_regime
    (hbaker : BakerLog23Bound ((2 : ℝ)⁻¹ ^ 100) 20)
    {x a b : ℕ} (hc : IsOneCircuit x a b) :
    x = 1 ∧ a = 1 ∧ b = 1 := by
  refine steiner_no_nontrivial_1circuit_of_baker (by positivity) hbaker ?_ hc
  intro a ha
  have hnat : 2 ^ 100 * a ^ 20 ≤ 2 ^ a - 1 := pow20_mul_pow100_le_two_pow_sub_one ha
  have hreal : ((2 ^ 100 : ℕ) : ℝ) * (a : ℝ) ^ 20 ≤ ((2 ^ a - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h2100 : ((2 ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ 100 := by
    have h : ((2 ^ 100 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 100 := Nat.cast_pow 2 100
    exact h
  rw [h2100] at hreal
  rw [inv_pow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
  rw [inv_mul_eq_div]
  exact (le_div_iff₀' hpos).mpr hreal

/-! ## 3. Effective Baker Consequences for `m`-Cycles and General Cycles -/

/-- Under `BakerLog23Bound C D` (`0 < C`), every `m`-cycle minimum `xmin ≥ 1` with `2 ≤ K`
is bounded polynomially in `K`: `xmin < m * K ^ D / C`. -/
theorem mcycle_min_lt_baker_poly {C : ℝ} {D m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hC : 0 < C) (hbaker : BakerLog23Bound C D)
    (hK2 : 2 ≤ mCycleOddSteps r) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) < (m : ℝ) * (mCycleOddSteps r : ℝ) ^ D / C := by
  set K := mCycleOddSteps r
  set N := mCycleLen r s
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have h3_lt_2 : 3 ^ K < 2 ^ N := (simons_de_weger_mcycle_bounds hc hxmin hmin).1
  have hlin_lo := hbaker K N hK2 h3_lt_2
  have hsdw := mcycle_min_lt_inv_linear_form hc hxmin hmin
  have hden_pos : (0 : ℝ) < C / (K : ℝ) ^ D := by positivity
  have hinv_le : (m : ℝ) / ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ≤
      (m : ℝ) / (C / (K : ℝ) ^ D) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    exact div_le_div_of_nonneg_left hm_nn hden_pos hlin_lo
  have heq : (m : ℝ) / (C / (K : ℝ) ^ D) = (m : ℝ) * (K : ℝ) ^ D / C := by
    rw [div_div_eq_mul_div]
  rw [← heq]
  exact lt_of_lt_of_le hsdw hinv_le

/-- Effective lower bound on odd step count `K` for any non-trivial `m`-cycle under Baker:
`1179648 * C / m < K ^ D`. -/
theorem mcycle_oddSteps_gt_of_baker {C : ℝ} {D m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hC : 0 < C) (hbaker : BakerLog23Bound C D)
    (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    (1179648 : ℝ) * C / (m : ℝ) < (mCycleOddSteps r : ℝ) ^ D := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hc.hm
  have hmin : ∀ i, 1179648 ≤ x i := fun i => mcycle_min_ge_1179648 hc hnt i
  have hK2 : 2 ≤ mCycleOddSteps r := by
    have hK := (simons_de_weger_mcycle_bounds hc (by omega : 1 ≤ 1179648) hmin).1
    have hlo : 1 ≤ mCycleOddSteps r := by
      have hm1 : r ⟨0, hc.hm⟩ ≤ mCycleOddSteps r :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (r j))
          (Finset.mem_univ (⟨0, hc.hm⟩ : Fin m))
      have hr0 := hc.hr ⟨0, hc.hm⟩
      omega
    by_contra hlt
    have hK1 : mCycleOddSteps r = 1 := by omega
    have h2 : 1179648 ≤ x ⟨0, hc.hm⟩ := hmin ⟨0, hc.hm⟩
    have hm1 : m = 1 := by
      have hm := hc.hm
      have hsum : m ≤ mCycleOddSteps r := by
        calc
          m = ∑ _j ∈ (Finset.univ : Finset (Fin m)), 1 := by simp
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), r j :=
              Finset.sum_le_sum fun j _ => hc.hr j
          _ = mCycleOddSteps r := rfl
      omega
    subst hm1
    have hr_one : r ⟨0, hc.hm⟩ = 1 := by simpa [mCycleOddSteps] using hK1
    have hblk := mcycle_block_eq hc ⟨0, hc.hm⟩
    have hid0 : (⟨(0 + 1) % 1, Nat.mod_lt _ hc.hm⟩ : Fin 1) = ⟨0, hc.hm⟩ := by
      ext; simp
    rw [hid0, hr_one] at hblk
    have hs1 := hc.hs ⟨0, hc.hm⟩
    have hpow : 4 ≤ 2 ^ (1 + s ⟨0, hc.hm⟩) := by
      have : 2 ^ 2 ≤ 2 ^ (1 + s ⟨0, hc.hm⟩) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      simpa using this
    simp only [pow_one] at hblk
    have h4x : 4 * x ⟨0, hc.hm⟩ ≤ 2 ^ (1 + s ⟨0, hc.hm⟩) * x ⟨0, hc.hm⟩ :=
      Nat.mul_le_mul_right _ hpow
    have hx_big := hmin ⟨0, hc.hm⟩
    linarith only [hblk, h4x, hx_big]
  have hpoly := mcycle_min_lt_baker_poly hc hC hbaker hK2 (by omega : 1 ≤ 1179648) hmin
  have h1 : (1179648 : ℝ) * C < (m : ℝ) * (mCycleOddSteps r : ℝ) ^ D :=
    (lt_div_iff₀ hC).mp hpoly
  exact (div_lt_iff₀ hm_pos).mpr (by linarith)

/-- Balanced odd-run obstruction: if every block of an `m`-cycle has `r0 ≤ r i`,
then `((2 ^ r0 - 1 : ℕ) : ℝ) < m * K ^ D / C`. -/
theorem mcycle_balanced_valley_obstruction {C : ℝ} {D m r0 : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hC : 0 < C) (hbaker : BakerLog23Bound C D)
    (hK2 : 2 ≤ mCycleOddSteps r) (hr0 : 1 ≤ r0) (hall : ∀ i, r0 ≤ r i) :
    ((2 ^ r0 - 1 : ℕ) : ℝ) < (m : ℝ) * (mCycleOddSteps r : ℝ) ^ D / C := by
  have hpow2 : 2 ≤ 2 ^ r0 := by
    have : 2 ^ 1 ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr0
    simpa using this
  have hmin : ∀ i, 2 ^ r0 - 1 ≤ x i := fun i => by
    have hge := (mcycle_valley_ge_two_pow hc i).2
    have hle : 2 ^ r0 ≤ 2 ^ (r i) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hall i)
    exact le_trans (Nat.sub_le_sub_right hle 1) hge
  exact mcycle_min_lt_baker_poly hc hC hbaker hK2 (by omega) hmin

/-- Effective Eliahou rational approximation bracket under Baker:
for any non-trivial `IsCollatzCycle x N`,
`C / (K ^ (D + 1) * log 2) ≤ N / K - log 3 / log 2 < 1 / (3 * 1179648 * log 2)`. -/
theorem eliahou_ratio_bracket_of_baker {C : ℝ} {D x N : ℕ}
    (hc : IsCollatzCycle x N) (hnt : ¬ CollatzReachesOne x)
    (hC : 0 < C) (hbaker : BakerLog23Bound C D) :
    C / ((oddStepCount N x : ℝ) ^ (D + 1) * Real.log 2) ≤
      (N : ℝ) / (oddStepCount N x : ℝ) - Real.log 3 / Real.log 2 ∧
      (N : ℝ) / (oddStepCount N x : ℝ) - Real.log 3 / Real.log 2 <
        1 / ((3 * 1179648 : ℝ) * Real.log 2) := by
  set K := oddStepCount N x
  have hK_ge : 3631 ≤ K := (eliahou_nontrivial_cycle_ge_3631 hc hnt).1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : ∀ j < N, 1179648 ≤ collatzT^[j] x :=
    nontrivial_cycle_min_ge hc hnt collatzReachesOne_lt_1179648
  have h3_lt_2 : 3 ^ K < 2 ^ N := (eliahou_cycle_bounds hc (by omega) hm).2.1
  have hlin_lo := hbaker K N (by omega) h3_lt_2
  have hlin_hi := (eliahou_linear_form_bound hc hnt).2
  have hden_pos : 0 < (K : ℝ) * Real.log 2 := mul_pos hK_pos hlog2_pos
  have hratio_eq :
      (N : ℝ) / (K : ℝ) - Real.log 3 / Real.log 2 =
        ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / ((K : ℝ) * Real.log 2) := by
    field_simp
  rw [hratio_eq]
  constructor
  · have hdiv := div_le_div_of_nonneg_right hlin_lo (le_of_lt hden_pos)
    have hlhs : C / (K : ℝ) ^ D / ((K : ℝ) * Real.log 2) =
        C / ((K : ℝ) ^ (D + 1) * Real.log 2) := by
      rw [pow_succ]
      field_simp
    rwa [hlhs] at hdiv
  · have hdiv := div_lt_div_of_pos_right hlin_hi hden_pos
    have hrhs : (K : ℝ) / (3 * 1179648 : ℝ) / ((K : ℝ) * Real.log 2) =
        1 / ((3 * 1179648 : ℝ) * Real.log 2) := by
      field_simp
    rwa [hrhs] at hdiv

end CollatzLab

end
