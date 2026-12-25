/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Interfaces.Family383
public import CollatzLab.ConditionalABC.Core.CycleEquation
public import CollatzLab.ConditionalABC.Core.RadicalBound
public import CollatzLab.ConditionalABC.Core.BakerInterface
public import CollatzLab.ConditionalABC.Theorems.OneCycle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Explicit Bounds for Fixed-`m` `qx + d` Cycles

This module proves conditional upper bounds on the total cycle length `L` of any generic
(non-exceptional) fixed-`m` `qx + d` cycle:
1. `qx_mcycle_len_bound_of_param_higher_abc_baker_free`: for any `0 < ε < 1` (zero Baker!),
   cancelling `log x₀` between `tupleHeight ≥ L * log 2 + log x₀ - log d` and
   `vojtaRadical ≤ log (2 * q * (q - 2) * d) + log x₀`, then substituting `x₀ < m * d * 2 ^ L`.
2. `qx_mcycle_len_bound_of_param_higher_abc_and_baker`: for any `ε > 0`, using a polynomial
   `BakerLog2qBound q C_B D` so the RHS grows only as `O(log N)`.
3. `qx_mcycle_generic_bounded_of_sharp_higher_abc`: direct specialization of
   `SharpHigherABCInterface` yielding a nonzero homogeneous exceptional polynomial `P` and
   an explicit finiteness bound `L < Lmax` outside `P = 0`.
4. `syracuse_bounded_trough_template_bound`: specialization to fixed-`m` Collatz (`3x+1`) cycles.

**Scope note**: These theorems apply strictly to **fixed** trough count `m`; they do not apply
to unbounded-`m` cycles (`m = Θ(N)`) or divergent forward trajectories.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Theorems

open CollatzLab.ConditionalABC.Interfaces
open CollatzLab.ConditionalABC.Core

/-- Baker-free explicit cycle-length bound for generic fixed-`m` `qx + d` cycles under
`ParamHigherABCInterface (2 * m + 1) ε C P` with `0 < ε < 1`. -/
theorem qx_mcycle_len_bound_of_param_higher_abc_baker_free
    {q d m : ℕ} {ε C : ℝ} {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hp : ParamHigherABCInterface (2 * m + 1) ε C P) (hε1 : ε < 1)
    {x ks bs : Fin m → ℕ} (hc : IsQxMCycle q d m x ks bs)
    (hnonexc : MvPolynomial.aeval
      ((fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P ≠ 0)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i) :
    (qxMCycleL ks bs : ℝ) <
      ((1 + ε) * Real.log (2 * q * (q - 2) * d : ℕ) + Real.log (d : ℝ) +
        ε * Real.log (m * d : ℝ) + C) / ((1 - ε) * Real.log 2) := by
  let a : Fin (2 * m + 2) → ℚ := fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)
  have hsum : ∑ i, a i = 0 := by
    dsimp [a]
    exact_mod_cast qxMCycleTuple_sum_eq_zero hc
  have hne : ∀ i, a i ≠ 0 := fun i => by
    dsimp [a]
    exact_mod_cast qxMCycleTuple_ne_zero hc i
  have hup := hp.bound a hsum hne hnonexc
  have hht := tupleHeight_qxMCycleTuple_ge hc
  have hrad := vojtaRadical_qxMCycleTuple_le hc
  have hε := hp.eps_pos
  have hx0_pos : (0 : ℝ) < (x ⟨0, hc.hm⟩ : ℝ) := by exact_mod_cast hc.hx ⟨0, hc.hm⟩
  have hM_pos : (0 : ℝ) < ((2 * q * (q - 2) * d : ℕ) : ℝ) := by
    have h1 := hc.hq3; have h2 := hc.hd_odd
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega)) (by omega) : 0 < 2 * q * (q - 2) * d)
  have hrad_split :
      Real.log ((2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ : ℕ) : ℝ) =
      Real.log ((2 * q * (q - 2) * d : ℕ) : ℝ) + Real.log (x ⟨0, hc.hm⟩ : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul hM_pos.ne' hx0_pos.ne'
  have hmid : (qxMCycleL ks bs : ℝ) * Real.log 2 + Real.log (x ⟨0, hc.hm⟩ : ℝ) - Real.log (d : ℝ) ≤
      (1 + ε) * (Real.log ((2 * q * (q - 2) * d : ℕ) : ℝ) + Real.log (x ⟨0, hc.hm⟩ : ℝ)) + C := by
    have h1 := mul_le_mul_of_nonneg_left hrad (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [hrad_split] at h1
    linarith
  have hx_lt := qx_mcycle_x_lt_two_pow hc (hc.hx ⟨0, hc.hm⟩) hmin
  have hmd_pos : (0 : ℝ) < (m * d : ℝ) := by
    have h1 := hc.hm; have h2 := hc.hd_odd
    exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < m * d)
  have hlog_x : Real.log (x ⟨0, hc.hm⟩ : ℝ) <
      Real.log (m * d : ℝ) + (qxMCycleL ks bs : ℝ) * Real.log 2 := by
    have hl := Real.log_lt_log hx0_pos hx_lt
    rw [Real.log_mul hmd_pos.ne' (by positivity), Real.log_pow] at hl
    exact hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (1 - ε) * Real.log 2 := mul_pos (by linarith) hlog2
  rw [lt_div_iff₀ hden]
  have hmul_x := mul_lt_mul_of_pos_left hlog_x hε
  linarith

/-- Baker-combined cycle-length bound for generic fixed-`m` `qx + d` cycles for **any** `ε > 0`
(no restriction `ε < 1`). -/
theorem qx_mcycle_len_bound_of_param_higher_abc_and_baker
    {q d m D : ℕ} {ε C C_B : ℝ} {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hp : ParamHigherABCInterface (2 * m + 1) ε C P)
    (hCB : 0 < C_B) (hbaker : BakerLog2qBound q C_B D)
    {x ks bs : Fin m → ℕ} (hc : IsQxMCycle q d m x ks bs)
    (hN2 : 2 ≤ qxMCycleN ks)
    (hnonexc : MvPolynomial.aeval
      ((fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P ≠ 0)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i) :
    (qxMCycleL ks bs : ℝ) <
      ((1 + ε) * Real.log (2 * q * (q - 2) * d : ℕ) + Real.log (d : ℝ) +
        ε * (Real.log (m * d : ℝ) + (D : ℝ) * Real.log (qxMCycleN ks : ℝ) - Real.log C_B) + C) /
        Real.log 2 := by
  let a : Fin (2 * m + 2) → ℚ := fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)
  have hsum : ∑ i, a i = 0 := by dsimp [a]; exact_mod_cast qxMCycleTuple_sum_eq_zero hc
  have hne : ∀ i, a i ≠ 0 := fun i => by dsimp [a]; exact_mod_cast qxMCycleTuple_ne_zero hc i
  have hup := hp.bound a hsum hne hnonexc
  have hht := tupleHeight_qxMCycleTuple_ge hc
  have hrad := vojtaRadical_qxMCycleTuple_le hc
  have hε := hp.eps_pos
  have hx0_pos : (0 : ℝ) < (x ⟨0, hc.hm⟩ : ℝ) := by exact_mod_cast hc.hx ⟨0, hc.hm⟩
  have hN_pos : (0 : ℝ) < (qxMCycleN ks : ℝ) := by exact_mod_cast (by omega : 1 ≤ qxMCycleN ks)
  have hmd_pos : (0 : ℝ) < (m * d : ℝ) := by
    have h1 := hc.hm; have h2 := hc.hd_odd
    exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < m * d)
  have hM_pos : (0 : ℝ) < ((2 * q * (q - 2) * d : ℕ) : ℝ) := by
    have h1 := hc.hq3; have h2 := hc.hd_odd
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega)) (by omega) : 0 < 2 * q * (q - 2) * d)
  have hrad_split :
      Real.log ((2 * q * (q - 2) * d * x ⟨0, hc.hm⟩ : ℕ) : ℝ) =
      Real.log ((2 * q * (q - 2) * d : ℕ) : ℝ) + Real.log (x ⟨0, hc.hm⟩ : ℝ) := by
    rw [Nat.cast_mul]; exact Real.log_mul hM_pos.ne' hx0_pos.ne'
  have hx_lt := qx_mcycle_x_lt_baker_poly hc hCB hbaker hN2 (hc.hx ⟨0, hc.hm⟩) hmin
  have hlog_x : Real.log (x ⟨0, hc.hm⟩ : ℝ) <
      Real.log (m * d : ℝ) + (D : ℝ) * Real.log (qxMCycleN ks : ℝ) - Real.log C_B := by
    have hl := Real.log_lt_log hx0_pos hx_lt
    rw [Real.log_div (by positivity) hCB.ne',
      Real.log_mul hmd_pos.ne' (by positivity), Real.log_pow] at hl
    exact hl
  have hmid : (qxMCycleL ks bs : ℝ) * Real.log 2 + Real.log (x ⟨0, hc.hm⟩ : ℝ) - Real.log (d : ℝ) ≤
      (1 + ε) * (Real.log ((2 * q * (q - 2) * d : ℕ) : ℝ) + Real.log (x ⟨0, hc.hm⟩ : ℝ)) + C := by
    have h1 := mul_le_mul_of_nonneg_left hrad (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [hrad_split] at h1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2]
  have hmul_x := mul_lt_mul_of_pos_left hlog_x hε
  linarith

/-- Generic fixed-`m` finiteness theorem directly from `SharpHigherABCInterface` (Baker-free). -/
theorem qx_mcycle_generic_bounded_of_sharp_higher_abc (h : SharpHigherABCInterface)
    (q d m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (P : MvPolynomial (Fin (2 * m + 1)) ℚ) (Lmax : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ (x ks bs : Fin m → ℕ) (hc : IsQxMCycle q d m x ks bs),
        MvPolynomial.aeval
          ((fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P ≠ 0 →
        (∀ i, x ⟨0, hc.hm⟩ ≤ x i) →
        (qxMCycleL ks bs : ℝ) < Lmax := by
  obtain ⟨P, C, _, hp⟩ := h.toParamRat (n := 2 * m + 1) (by omega) hε
  refine ⟨P,
    ((1 + ε) * Real.log (2 * q * (q - 2) * d : ℕ) + Real.log (d : ℝ) +
      ε * Real.log (m * d : ℝ) + C) / ((1 - ε) * Real.log 2),
    hp.P_ne_zero, hp.P_hom, ?_⟩
  intro x ks bs hc hnonexc hmin
  exact qx_mcycle_len_bound_of_param_higher_abc_baker_free hp hε1 hc hnonexc hmin

/-- Specialization to fixed-`m` Syracuse / standard Collatz (`3x+1`) cycle templates. -/
theorem syracuse_bounded_trough_template_bound
    {m : ℕ} {ε C : ℝ} {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hp : ParamHigherABCInterface (2 * m + 1) ε C P) (hε1 : ε < 1)
    {x ks bs : Fin m → ℕ} (hc : IsQxMCycle 3 1 m x ks bs)
    (hnonexc : MvPolynomial.aeval
      ((fun j => (qxMCycleTuple 3 1 m hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P ≠ 0)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i) :
    (qxMCycleL ks bs : ℝ) <
      ((1 + ε) * Real.log 6 + ε * Real.log (m : ℝ) + C) / ((1 - ε) * Real.log 2) := by
  have hb := qx_mcycle_len_bound_of_param_higher_abc_baker_free hp hε1 hc hnonexc hmin
  simpa [show (2 * 3 * (3 - 2) * 1 : ℕ) = 6 by decide] using hb

/-! ## 2. Exact 2-Adic Valuation Profile, Subsum Exclusion & `m = 2` Dichotomy -/

/-- Explicit 2-adic valuation profile of `qxMCycleTuple`:
`v₂(a 0) = L`, `v₂(a 1) = 0`, `v₂(a (2 + j)) = B j`, `v₂(a (2 + m + j)) = B j + ks j`. -/
def qxMCycleV2 {m : ℕ} (ks bs : Fin m → ℕ) (i : Fin (2 * m + 2)) : ℕ :=
  if _h0 : i.val = 0 then
    qxMCycleL ks bs
  else if _h1 : i.val = 1 then
    0
  else if _h2 : i.val < 2 + m then
    qxMCycleB ks bs ⟨i.val - 2, by omega⟩
  else
    qxMCycleB ks bs ⟨i.val - 2 - m, by omega⟩ + ks ⟨i.val - 2 - m, by omega⟩

private lemma q_pow_mod2 {q : ℕ} (hq : q % 2 = 1) (k : ℕ) : q ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma dvd_and_not_dvd_succ_of_mul_odd {v oddPart : ℕ} {z : ℤ}
    (hodd : oddPart % 2 = 1) (habs : z.natAbs = 2 ^ v * oddPart) :
    ((2 : ℤ) ^ v ∣ z) ∧ ¬ ((2 : ℤ) ^ (v + 1) ∣ z) := by
  have hdvdN : 2 ^ v ∣ z.natAbs := ⟨oddPart, habs⟩
  have hnotN : ¬ (2 ^ (v + 1) ∣ z.natAbs) := by
    rintro ⟨c, hc⟩
    rw [habs, pow_succ] at hc
    have hmul : 2 ^ v * oddPart = 2 ^ v * (2 * c) := by linarith
    have hcan := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ v) hmul
    omega
  constructor
  · exact Int.natCast_dvd.mpr (by simpa [Nat.cast_pow] using hdvdN)
  · intro hd
    have hcast : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ z := by simpa [Nat.cast_pow] using hd
    exact hnotN (Int.natCast_dvd.mp hcast)

/-- Exact 2-adic valuation of every entry of `qxMCycleTuple` (since `q - 2`, `q`, `d`, `x 0`
are all odd). -/
theorem qxMCycleTuple_v2_exact {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (i : Fin (2 * m + 2)) :
    let v := qxMCycleV2 ks bs i
    let a := qxMCycleTuple q d m hc.hm x ks bs
    ((2 : ℤ) ^ v ∣ a i) ∧ ¬ ((2 : ℤ) ^ (v + 1) ∣ a i) := by
  have hx0_odd : x ⟨0, hc.hm⟩ % 2 = 1 := by
    simpa using hc.odd_steps ⟨0, hc.hm⟩ 0 (hc.hk ⟨0, hc.hm⟩)
  have hqm2_odd : (q - 2) % 2 = 1 := by have := hc.hq3; have := hc.hq_odd; omega
  dsimp only
  by_cases h0 : i.val = 0
  · simp only [qxMCycleV2, qxMCycleTuple, h0, ↓reduceDIte, ↓reduceIte]
    refine dvd_and_not_dvd_succ_of_mul_odd (oddPart := (q - 2) * x ⟨0, hc.hm⟩) ?_ ?_
    · rw [Nat.mul_mod, hqm2_odd, hx0_odd]
    · rw [Int.natAbs_natCast]; ring
  by_cases h1 : i.val = 1
  · simp only [qxMCycleV2, qxMCycleTuple, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, ↓reduceIte]
    refine dvd_and_not_dvd_succ_of_mul_odd
      (oddPart := (q - 2) * q ^ qxMCycleN ks * x ⟨0, hc.hm⟩) ?_ ?_
    · rw [Nat.mul_mod, Nat.mul_mod (q - 2), hqm2_odd, q_pow_mod2 hc.hq_odd, hx0_odd]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, pow_zero, one_mul]
  by_cases h2 : i.val < 2 + m
  · simp only [qxMCycleV2, qxMCycleTuple, h0, h1, h2, ↓reduceDIte, ↓reduceIte]
    set j : Fin m := ⟨i.val - 2, by omega⟩
    refine dvd_and_not_dvd_succ_of_mul_odd
      (oddPart := d * q ^ (qxMCycleA ks j + ks j)) ?_ ?_
    · rw [Nat.mul_mod, hc.hd_odd, q_pow_mod2 hc.hq_odd]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, mul_comm]
  · simp only [qxMCycleV2, qxMCycleTuple, h0, h1, h2, ↓reduceDIte, ↓reduceIte]
    set j : Fin m := ⟨i.val - 2 - m, by omega⟩
    refine dvd_and_not_dvd_succ_of_mul_odd (oddPart := d * q ^ (qxMCycleA ks j)) ?_ ?_
    · rw [Nat.mul_mod, hc.hd_odd, q_pow_mod2 hc.hq_odd]
    · rw [Int.natAbs_natCast, mul_comm]

private lemma qxMCycleB_add_block_le {m : ℕ} (ks bs : Fin m → ℕ) (j : Fin m) :
    qxMCycleB ks bs j + (ks j + bs j) ≤ qxMCycleL ks bs := by
  unfold qxMCycleB qxMCycleL
  have hnot : j ∉ Finset.univ.filter (fun t : Fin m => t.val < j.val) := by simp
  have hle : ∑ t ∈ insert j (Finset.univ.filter (fun t : Fin m => t.val < j.val)),
      (ks t + bs t) ≤ ∑ t : Fin m, (ks t + bs t) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert hnot] at hle
  linarith

private lemma qxMCycleB_step_le {m : ℕ} (ks bs : Fin m → ℕ) {a b : Fin m} (hab : a.val < b.val) :
    qxMCycleB ks bs a + (ks a + bs a) ≤ qxMCycleB ks bs b := by
  unfold qxMCycleB
  have hsub : insert a (Finset.univ.filter (fun t : Fin m => t.val < a.val)) ⊆
      Finset.univ.filter (fun t : Fin m => t.val < b.val) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | hlt
    · exact hab
    · omega
  have hnot : a ∉ Finset.univ.filter (fun t : Fin m => t.val < a.val) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := fun t => ks t + bs t) hsub
  rw [Finset.sum_insert hnot] at hle
  linarith

private lemma qxMCycleB_eq_zero_iff {m : ℕ} {ks bs : Fin m → ℕ}
    (hk : ∀ j, 1 ≤ ks j) (j : Fin m) :
    qxMCycleB ks bs j = 0 ↔ j.val = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hlt : (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin m).val < j.val := by dsimp; omega
    have hstep := qxMCycleB_step_le ks bs hlt
    have hk0 := hk ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    omega
  · intro hj0
    have hempty : Finset.univ.filter (fun t : Fin m => t.val < j.val) = ∅ := by
      ext t; simp [hj0]
    rw [qxMCycleB, hempty, Finset.sum_empty]

/-- Exactly indices `1` and `2` have 2-adic valuation `0`. -/
theorem qxMCycleV2_eq_zero_iff {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (i : Fin (2 * m + 2)) :
    qxMCycleV2 ks bs i = 0 ↔ i.val = 1 ∨ i.val = 2 := by
  have hm := hc.hm
  unfold qxMCycleV2
  split_ifs with h0 h1 h2
  · have hBle := qxMCycleB_add_block_le ks bs ⟨0, hm⟩
    have hk0 := hc.hk ⟨0, hm⟩
    have hb0 := hc.hb ⟨0, hm⟩
    omega
  · simp [h1]
  · rw [qxMCycleB_eq_zero_iff hc.hk]
    dsimp; omega
  · have hk' := hc.hk ⟨i.val - 2 - m, by omega⟩
    omega

/-- Away from the unique collision pair `{1, 2}`, all entries of `qxMCycleV2` are pairwise
distinct. -/
theorem qxMCycleV2_eq_imp_one_two {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {i j : Fin (2 * m + 2)}
    (hij : i ≠ j) (heq : qxMCycleV2 ks bs i = qxMCycleV2 ks bs j) :
    (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) := by
  have hlt_0 : ∀ t : Fin (2 * m + 2), t.val ≠ 0 → qxMCycleV2 ks bs t < qxMCycleL ks bs := by
    intro t ht0
    unfold qxMCycleV2
    simp only [ht0, ↓reduceDIte]
    split_ifs with ht1 ht2
    · have hBle := qxMCycleB_add_block_le ks bs ⟨0, hc.hm⟩
      have hk0 := hc.hk ⟨0, hc.hm⟩
      have hb0 := hc.hb ⟨0, hc.hm⟩
      omega
    · set u : Fin m := ⟨t.val - 2, by omega⟩
      have hBle := qxMCycleB_add_block_le ks bs u
      have hku := hc.hk u
      have hbu := hc.hb u
      omega
    · set u : Fin m := ⟨t.val - 2 - m, by omega⟩
      have hBle := qxMCycleB_add_block_le ks bs u
      have hbu := hc.hb u
      omega
  have hi0 : i.val ≠ 0 := by
    intro h0
    have hj0 : j.val ≠ 0 := fun hj => hij (Fin.ext (by omega))
    have hlt := hlt_0 j hj0
    rw [show qxMCycleV2 ks bs i = qxMCycleL ks bs by simp [qxMCycleV2, h0]] at heq
    omega
  have hj0 : j.val ≠ 0 := by
    intro h0
    have hlt := hlt_0 i hi0
    rw [show qxMCycleV2 ks bs j = qxMCycleL ks bs by simp [qxMCycleV2, h0]] at heq
    omega
  by_cases hi1 : i.val = 1
  · have hv0 : qxMCycleV2 ks bs j = 0 := by rw [← heq]; simp [qxMCycleV2, hi1]
    rcases (qxMCycleV2_eq_zero_iff hc j).mp hv0 with hj1 | hj2
    · exact absurd (Fin.ext (by omega)) hij
    · exact Or.inl ⟨hi1, hj2⟩
  by_cases hj1 : j.val = 1
  · have hv0 : qxMCycleV2 ks bs i = 0 := by rw [heq]; simp [qxMCycleV2, hj1]
    rcases (qxMCycleV2_eq_zero_iff hc i).mp hv0 with hi1' | hi2
    · exact absurd hi1' hi1
    · exact Or.inr ⟨hi2, hj1⟩
  exfalso
  have hmid_ne : ∀ (a b : Fin m), qxMCycleB ks bs a ≠ qxMCycleB ks bs b + ks b := fun a b heqB => by
    by_cases hab : a.val ≤ b.val
    · rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
      · have : a = b := Fin.ext heq_ab
        subst this
        have := hc.hk a; omega
      · have hstep := qxMCycleB_step_le ks bs hlt_ab
        have := hc.hk a; have := hc.hb a; omega
    · have hstep := qxMCycleB_step_le ks bs (show b.val < a.val by omega)
      have := hc.hb b; omega
  have hA_inj : ∀ (a b : Fin m), qxMCycleB ks bs a = qxMCycleB ks bs b → a = b := fun a b hB => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := qxMCycleB_step_le ks bs hlt; have := hc.hk a; omega
    · have := qxMCycleB_step_le ks bs hgt; have := hc.hk b; omega
  have hB_inj : ∀ (a b : Fin m),
      qxMCycleB ks bs a + ks a = qxMCycleB ks bs b + ks b → a = b := fun a b hB => by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := qxMCycleB_step_le ks bs hlt; have := hc.hb a; have := hc.hk b; omega
    · have := qxMCycleB_step_le ks bs hgt; have := hc.hb b; have := hc.hk a; omega
  unfold qxMCycleV2 at heq
  simp only [hi0, hi1, hj0, hj1, ↓reduceDIte] at heq
  split_ifs at heq with hi2 hj2
  · have := hA_inj _ _ heq
    have := congrArg Fin.val this; dsimp at this
    exact hij (Fin.ext (by omega))
  · exact hmid_ne _ _ heq
  · exact hmid_ne _ _ heq.symm
  · have := hB_inj _ _ heq
    have := congrArg Fin.val this; dsimp at this
    exact hij (Fin.ext (by omega))

private lemma unique_min_v2_sum_ne_zero {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {S : Finset (Fin (2 * m + 2))} {t : Fin (2 * m + 2)}
    (ht : t ∈ S) (hstrict : ∀ j ∈ S, j ≠ t → qxMCycleV2 ks bs t < qxMCycleV2 ks bs j) :
    ∑ i ∈ S, qxMCycleTuple q d m hc.hm x ks bs i ≠ 0 := by
  intro hsum
  set v := qxMCycleV2 ks bs t
  set a := qxMCycleTuple q d m hc.hm x ks bs
  have hsplit := Finset.add_sum_erase S a ht
  rw [hsum] at hsplit
  have hrest_dvd : (2 : ℤ) ^ (v + 1) ∣ ∑ j ∈ S.erase t, a j :=
    Finset.dvd_sum fun j hj => by
      have hlt := hstrict j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      have hd := (qxMCycleTuple_v2_exact hc j).1
      exact (pow_dvd_pow (2 : ℤ) (by omega : v + 1 ≤ qxMCycleV2 ks bs j)).trans hd
  have ht_dvd : (2 : ℤ) ^ (v + 1) ∣ a t := by
    have : a t = -(∑ j ∈ S.erase t, a j) := by linarith
    rw [this]; exact dvd_neg.mpr hrest_dvd
  exact (qxMCycleTuple_v2_exact hc t).2 ht_dvd

/-- **Unconditional all-`m` exclusion of all non-empty proper vanishing subsums**
(`1 ≤ |S| ≤ 2m + 1`) of `qxMCycleTuple` for every odd `q ≥ 3`, odd `d ≥ 1`, `gcd(q, d) = 1`. -/
theorem qxMCycleTuple_no_proper_vanishing_subsum {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs)
    {S : Finset (Fin (2 * m + 2))} (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    ∑ i ∈ S, qxMCycleTuple q d m hc.hm x ks bs i ≠ 0 := by
  set a := qxMCycleTuple q d m hc.hm x ks bs
  have hcase : ∀ (T : Finset (Fin (2 * m + 2))), T.Nonempty →
      ¬ ((⟨1, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ T ∧
         (⟨2, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ T) →
      ∑ i ∈ T, a i ≠ 0 := by
    intro T hTne hno12
    obtain ⟨t, htT, htmin⟩ := Finset.exists_min_image T (qxMCycleV2 ks bs) hTne
    refine unique_min_v2_sum_ne_zero hc htT fun j hjT hjne => ?_
    have hle := htmin j hjT
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      rcases qxMCycleV2_eq_imp_one_two hc hjne heq.symm with ⟨hj1, ht2⟩ | ⟨hj2, ht1⟩
      · exact hno12 ⟨by rwa [show (⟨1, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) = j
            from Fin.ext hj1.symm],
          by rwa [show (⟨2, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) = t
            from Fin.ext ht2.symm]⟩
      · exact hno12 ⟨by rwa [show (⟨1, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) = t
            from Fin.ext ht1.symm],
          by rwa [show (⟨2, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) = j
            from Fin.ext hj2.symm]⟩
    · exact hlt
  by_cases h12 : (⟨1, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ S ∧
      (⟨2, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ S
  · have hcomp_ne : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hprop
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      rw [hempty] at this
      exact (Finset.notMem_empty i) this
    have hcomp_no12 : ¬ ((⟨1, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ Sᶜ ∧
        (⟨2, by have := hc.hm; omega⟩ : Fin (2 * m + 2)) ∈ Sᶜ) := by
      intro hc12
      exact (Finset.mem_compl.mp hc12.1) h12.1
    have hcomp_nz := hcase Sᶜ hcomp_ne hcomp_no12
    have htot := qxMCycleTuple_sum_eq_zero hc
    have hadd := Finset.sum_add_sum_compl S a
    intro hS0
    apply hcomp_nz
    linarith
  · exact hcase S hne h12

/-- Explicit `m = 2` corollary: all `62` non-empty proper subsums of the 6-term `qx + d`
2-cycle tuple are unconditionally nonzero. -/
theorem qx_two_cycle_no_proper_vanishing_subsum {q d : ℕ} {x ks bs : Fin 2 → ℕ}
    (hc : IsQxMCycle q d 2 x ks bs)
    {S : Finset (Fin 6)} (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    ∑ i ∈ S, qxMCycleTuple q d 2 hc.hm x ks bs i ≠ 0 :=
  qxMCycleTuple_no_proper_vanishing_subsum hc hne hprop

/-- Explicit `m = 2` degenerate-valley reduction (`m' = 1`): if `x 0 = x 1` in a `qx + d`
2-cycle, block 0 alone already forms a valid `qx + d` 1-circuit! -/
theorem qx_two_cycle_equal_valley_reduces_to_one_circuit {q d : ℕ} {x ks bs : Fin 2 → ℕ}
    (hc : IsQxMCycle q d 2 x ks bs) (heq : x 0 = x 1) :
    IsQxOneCircuit q d (x 0) (ks 0) (bs 0) where
  hq3 := hc.hq3
  hq_odd := hc.hq_odd
  hd_odd := hc.hd_odd
  hcop := hc.hcop
  hx := hc.hx 0
  hn := hc.hk 0
  hb := hc.hb 0
  odd_steps := hc.odd_steps 0
  even_steps := hc.even_steps 0
  period := by
    have ht := hc.transition 0
    simpa [heq] using ht

/-- Explicit `m = 2` degenerate branch bound: when `x 0 = x 1`, `ParamABCInterface δ C` alone
(zero exceptions, zero higher `abc`) yields the sharp 1-circuit bound on `ks 0` and `x 0`. -/
theorem qx_two_cycle_equal_valley_param_abc_bound {q d : ℕ} {δ C : ℝ}
    (h : ParamABCInterface δ C) {x ks bs : Fin 2 → ℕ}
    (hc : IsQxMCycle q d 2 x ks bs) (heq : x 0 = x 1)
    (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log (q : ℝ)) :
    (ks 0 : ℝ) < oneCycleMaxN q d δ C ∧ x 0 < d * q ^ (ks 0) :=
  qx_one_circuit_bounds_of_param_abc h (qx_two_cycle_equal_valley_reduces_to_one_circuit hc heq)
    hdenom

/-- **Complete `m = 2` branch dichotomy** combining `m' = 1` degenerate reduction, unconditional
62-subsum non-vanishing, and `ParamHigherABCInterface 5`:
* **Branch 1 (`x 0 = x 1`, degenerate `m' = 1`)**: reduces directly to `IsQxOneCircuit` with the
  exception-free 3-term `abc` bound `oneCycleMaxN q d δ C`.
* **Branch 2 (`x 0 < x 1`, genuine 2-cycle)**: all 62 proper non-empty subsums of the 6-term
  `S`-unit tuple are unconditionally nonzero, AND either the tuple lies on the exceptional
  hypersurface `P = 0` or its total length `L` satisfies the explicit Baker-free upper bound. -/
theorem qx_two_cycle_branch_dichotomy {q d : ℕ} {δ C ε C_h : ℝ}
    {P : MvPolynomial (Fin 5) ℚ}
    (h1 : ParamABCInterface δ C)
    (h2 : ParamHigherABCInterface 5 ε C_h P) (hε1 : ε < 1)
    (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log (q : ℝ))
    {x ks bs : Fin 2 → ℕ} (hc : IsQxMCycle q d 2 x ks bs) (hmin : x 0 ≤ x 1) :
    (x 0 = x 1 ∧ IsQxOneCircuit q d (x 0) (ks 0) (bs 0) ∧
      (ks 0 : ℝ) < oneCycleMaxN q d δ C ∧ x 0 < d * q ^ (ks 0)) ∨
    (x 0 < x 1 ∧
      (∀ S : Finset (Fin 6), S.Nonempty → S ≠ Finset.univ →
        ∑ i ∈ S, qxMCycleTuple q d 2 hc.hm x ks bs i ≠ 0) ∧
      (MvPolynomial.aeval
          ((fun j => (qxMCycleTuple q d 2 hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P = 0 ∨
        (qxMCycleL ks bs : ℝ) <
          ((1 + ε) * Real.log (2 * q * (q - 2) * d : ℕ) + Real.log (d : ℝ) +
            ε * Real.log (2 * d : ℝ) + C_h) / ((1 - ε) * Real.log 2))) := by
  rcases eq_or_lt_of_le hmin with heq | hlt
  · left
    have h1c := qx_two_cycle_equal_valley_reduces_to_one_circuit hc heq
    have hb := qx_one_circuit_bounds_of_param_abc h1 h1c hdenom
    exact ⟨heq, h1c, hb.1, hb.2⟩
  · right
    refine ⟨hlt, fun S hne hprop => qx_two_cycle_no_proper_vanishing_subsum hc hne hprop, ?_⟩
    by_cases hexc : MvPolynomial.aeval
        ((fun j => (qxMCycleTuple q d 2 hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P = 0
    · exact Or.inl hexc
    · right
      have hall_min : ∀ i : Fin 2, x ⟨0, hc.hm⟩ ≤ x i := fun i => by
        fin_cases i
        · exact le_rfl
        · exact hmin
      exact qx_mcycle_len_bound_of_param_higher_abc_baker_free h2 hε1 hc hexc hall_min

end CollatzLab.ConditionalABC.Theorems
