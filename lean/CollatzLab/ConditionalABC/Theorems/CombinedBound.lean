/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Certs.LowRangeElim
public import CollatzLab.ConditionalABC.Certs.CongruenceSieve
public import CollatzLab.ConditionalABC.Theorems.OneCycle
public import CollatzLab.ConditionalABC.Theorems.GenQxPlusD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dual-Layer Stitched Bounds (`LowRangeElim` + `OneCycle`)

This module stitches together:
* the pure-kernel low-range certificates in `Certs/LowRangeElim.lean` (`by decide`, zero
  `native_decide`), and
* the conditional upper bounds in `Theorems/OneCycle.lean` and `Theorems/GenQxPlusD.lean`.

Two distinct regimes are kept rigorously separate:
1. **Small-constant regime** (`ParamABCInterface δ C`): e.g. `5x+1` with `δ = 1/2, C ≤ 10^45`,
   and `3x+1` with `δ = 1/2, C ≤ 10^200`.
2. **Astronomical-constant regime** (`EffectiveABCInterface.cutoff δ`): symbolic split theorem
   `collatz_one_circuit_effective_abc_split`.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Theorems

open CollatzLab.ConditionalABC.Interfaces
open CollatzLab.ConditionalABC.Core
open CollatzLab.ConditionalABC.Certs

private lemma log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

private lemma log_two_lt : Real.log 2 < (0.6932 : ℝ) := by
  have := Real.log_two_lt_d9
  linarith

private lemma log_three_lt : Real.log 3 < (1.0987 : ℝ) := by
  have h2 : (3 : ℝ) < Real.exp 1.0987 := by
    have hsplit : Real.exp (1.0987 : ℝ) = Real.exp 1 * Real.exp 0.0987 := by
      rw [← Real.exp_add]; norm_num
    have h09 : (1 + 0.0987 + 0.0987 ^ 2 / 2 + 0.0987 ^ 3 / 6 : ℝ) ≤ Real.exp 0.0987 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.0987) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he1 : (2.718281828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hprod := mul_le_mul he1.le h09 (by norm_num) (Real.exp_pos 1).le
    rw [hsplit]
    linarith
  have := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at this

private lemma log_five_lt : Real.log 5 < (1.6095 : ℝ) := by
  have h2 : (5 : ℝ) < Real.exp 1.6095 := by
    have hsplit : Real.exp (1.6095 : ℝ) = Real.exp 1 * Real.exp 0.6095 := by
      rw [← Real.exp_add]; norm_num
    have h06 : (1 + 0.6095 + 0.6095 ^ 2 / 2 + 0.6095 ^ 3 / 6 + 0.6095 ^ 4 / 24 +
        0.6095 ^ 5 / 120 : ℝ) ≤ Real.exp 0.6095 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6095) 6
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he1 : (2.718281828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hprod := mul_le_mul he1.le h06 (by norm_num) (Real.exp_pos 1).le
    rw [hsplit]
    linarith
  have := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at this

private lemma log_ten_lt : Real.log 10 < (2.3027 : ℝ) := by
  have : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt, log_five_lt]

private lemma log_six_lt : Real.log 6 < (1.7919 : ℝ) := by
  have : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt, log_three_lt]

/-- Dual-layer stitched theorem for `3x+1` under `ParamABCInterface (1/2) C` (`C ≤ 10^200`). -/
theorem collatz_no_nontrivial_one_circuit_of_param_abc_le_1000 {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) (hC : C ≤ (10 : ℝ) ^ (200 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 1) ∨ (1000 < x ∧ x < 3 ^ n ∧ (n : ℝ) < 1000) := by
  by_cases hx : x ≤ 1000
  · exact Or.inl (collatz_one_circuit_no_nontrivial_le_1000 hc hx)
  · right
    have hdenom : 0 < (1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3 := by
      linarith [log_two_gt, log_three_lt]
    have hb := collatz_one_circuit_bounds_of_param_abc h hc hdenom
    have hlogC : Real.log C ≤ 200 * Real.log 10 := by
      have hl := Real.log_le_log h.C_pos hC
      rwa [Real.log_pow] at hl
    have hn_lt : (n : ℝ) < 1000 := by
      have h1 := hb.1
      rw [lt_div_iff₀ hdenom] at h1
      by_contra hge
      have hge' : (1000 : ℝ) ≤ (n : ℝ) := le_of_not_gt hge
      have hmul : (1000 : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) ≤
          (n : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) :=
        mul_le_mul_of_nonneg_right hge' hdenom.le
      linarith [log_two_gt, log_two_lt, log_three_lt, log_six_lt, log_ten_lt]
    exact ⟨by omega, hb.2, hn_lt⟩

/-- Dual-layer stitched theorem for `5x+1` under `ParamABCInterface (1/2) C` (`C ≤ 10^45`). -/
theorem five_x_plus_one_exact_one_circuits_of_param_abc_le_500 {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) (hC : C ≤ (10 : ℝ) ^ (45 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨
    (x = 13 ∧ n = 3 ∧ b = 4) ∨
    (500 < x ∧ x < 5 ^ n ∧ (n : ℝ) < 500) := by
  by_cases hx : x ≤ 500
  · rcases five_x_plus_one_one_circuit_exact_le_500 hc hx with h1 | h13
    · exact Or.inl h1
    · exact Or.inr (Or.inl h13)
  · right; right
    have hb := five_x_plus_one_one_circuit_bounds_of_param_abc h hc
    have hlogC : Real.log C ≤ 45 * Real.log 10 := by
      have hl := Real.log_le_log h.C_pos hC
      rwa [Real.log_pow] at hl
    have hdenom : 0 < (3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5 := by
      linarith [log_two_gt, log_five_lt]
    have hn_lt : (n : ℝ) < 500 := by
      have h1 := hb.1
      rw [lt_div_iff₀ hdenom] at h1
      by_contra hge
      have hge' : (500 : ℝ) ≤ (n : ℝ) := le_of_not_gt hge
      have hmul : (500 : ℝ) * ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) ≤
          (n : ℝ) * ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) :=
        mul_le_mul_of_nonneg_right hge' hdenom.le
      linarith [log_two_gt, log_two_lt, log_five_lt, log_ten_lt]
    exact ⟨by omega, hb.2, hn_lt⟩

/-- Dual-layer stitched theorem for `3x+5` under `ParamABCInterface (1/2) C`. -/
theorem three_x_plus_five_exact_one_circuits_of_param_abc_le_500 {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) {x n b : ℕ} (hc : IsQxOneCircuit 3 5 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 2) ∨
    (x = 5 ∧ n = 1 ∧ b = 1) ∨
    (x = 19 ∧ n = 3 ∧ b = 2) ∨
    (500 < x ∧ x < 5 * 3 ^ n ∧
      (n : ℝ) < (Real.log C + (3 / 2 : ℝ) * Real.log 30 + (1 / 2 : ℝ) * Real.log 6) /
        ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3)) := by
  by_cases hx : x ≤ 500
  · rcases three_x_plus_five_one_circuit_exact_le_500 hc hx with h1 | h5 | h19
    · exact Or.inl h1
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (Or.inl h19))
  · right; right; right
    have hdenom : 0 < (1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3 := by
      linarith [log_two_gt, log_three_lt]
    have hb := three_x_plus_five_one_circuit_bounds_of_param_abc h hc hdenom
    exact ⟨by omega, hb.2, by norm_num at hb; exact hb.1⟩

/-- Astronomical-constant split theorem for `3x+1` under `EffectiveABCInterface`:
pure kernel certification exhausts `x ≤ 1000`, leaving only the symbolic tower bound above. -/
theorem collatz_one_circuit_effective_abc_split (h : EffectiveABCInterface)
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 1) ∨
    (1000 < x ∧ x < 3 ^ n ∧
      (n : ℝ) < (Real.log (cutoff 1 : ℝ) + 2 * Real.log 6 + Real.log 2) /
        (2 * Real.log 2 - Real.log 3)) := by
  by_cases hx : x ≤ 1000
  · exact Or.inl (collatz_one_circuit_no_nontrivial_le_1000 hc hx)
  · right
    have hb := collatz_one_circuit_bounds_of_effective_abc h hc
    exact ⟨by omega, hb.2, hb.1⟩

/-- **Zero-gap complete `3x+1` 1-circuit classification** (ALL `x : ℕ`, unbounded `x`):
under `ParamABCInterface (1/2) C` with `C ≤ 10^200`, the unique 1-circuit is `(1, 1, 1)`. -/
theorem collatz_no_nontrivial_one_circuit_complete {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) (hC : C ≤ (10 : ℝ) ^ (200 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    x = 1 ∧ n = 1 ∧ b = 1 := by
  have hdenom : 0 < (1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3 := by
    linarith [log_two_gt, log_three_lt]
  have hb := collatz_one_circuit_bounds_of_param_abc h hc hdenom
  have hlogC : Real.log C ≤ 200 * Real.log 10 := by
    have hl := Real.log_le_log h.C_pos hC
    rwa [Real.log_pow] at hl
  have hn_lt : (n : ℝ) < 1000 := by
    have h1 := hb.1
    rw [lt_div_iff₀ hdenom] at h1
    by_contra hge
    have hge' : (1000 : ℝ) ≤ (n : ℝ) := le_of_not_gt hge
    have hmul : (1000 : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) ≤
        (n : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) :=
      mul_le_mul_of_nonneg_right hge' hdenom.le
    linarith [log_two_gt, log_two_lt, log_three_lt, log_six_lt, log_ten_lt]
  have hn_le : n ≤ 1000 := by exact_mod_cast hn_lt.le
  exact collatz_one_circuit_exact_n_le_1000 hc hn_le

/-- **Zero-gap complete `5x+1` 1-circuit classification** (ALL `x : ℕ`, unbounded `x`):
under `ParamABCInterface (1/2) C` with `C ≤ 10^45`, the unique 1-circuits are `(1, 2, 3)` and
`(13, 3, 4)`. -/
theorem five_x_plus_one_exact_one_circuits_complete {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) (hC : C ≤ (10 : ℝ) ^ (45 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨ (x = 13 ∧ n = 3 ∧ b = 4) := by
  have hb := five_x_plus_one_one_circuit_bounds_of_param_abc h hc
  have hlogC : Real.log C ≤ 45 * Real.log 10 := by
    have hl := Real.log_le_log h.C_pos hC
    rwa [Real.log_pow] at hl
  have hdenom : 0 < (3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5 := by
    linarith [log_two_gt, log_five_lt]
  have hn_lt : (n : ℝ) < 500 := by
    have h1 := hb.1
    rw [lt_div_iff₀ hdenom] at h1
    by_contra hge
    have hge' : (500 : ℝ) ≤ (n : ℝ) := le_of_not_gt hge
    have hmul : (500 : ℝ) * ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) ≤
        (n : ℝ) * ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) :=
      mul_le_mul_of_nonneg_right hge' hdenom.le
    linarith [log_two_gt, log_two_lt, log_five_lt, log_ten_lt]
  have hn_le : n ≤ 500 := by exact_mod_cast hn_lt.le
  exact five_x_plus_one_one_circuit_exact_n_le_500 hc hn_le

private lemma log_thirty_lt : Real.log 30 < (3.4014 : ℝ) := by
  have : Real.log (30 : ℝ) = Real.log 3 + Real.log 10 := by
    rw [show (30 : ℝ) = 3 * 10 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_three_lt, log_ten_lt]

/-- **Zero-gap complete `3x+5` 1-circuit classification** (ALL `x : ℕ`, unbounded `x`):
under `ParamABCInterface (1/2) C` with `C ≤ 10^100`, the unique 1-circuits are `(1, 1, 2)`,
`(5, 1, 1)`, and `(19, 3, 2)`. -/
theorem three_x_plus_five_exact_one_circuits_complete {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) (hC : C ≤ (10 : ℝ) ^ (100 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 3 5 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 2) ∨ (x = 5 ∧ n = 1 ∧ b = 1) ∨ (x = 19 ∧ n = 3 ∧ b = 2) := by
  have hdenom : 0 < (1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3 := by
    linarith [log_two_gt, log_three_lt]
  have hb := three_x_plus_five_one_circuit_bounds_of_param_abc h hc hdenom
  have hlogC : Real.log C ≤ 100 * Real.log 10 := by
    have hl := Real.log_le_log h.C_pos hC
    rwa [Real.log_pow] at hl
  have hn_lt : (n : ℝ) < 500 := by
    have h1 := hb.1
    rw [lt_div_iff₀ hdenom] at h1
    by_contra hge
    have hge' : (500 : ℝ) ≤ (n : ℝ) := le_of_not_gt hge
    have hmul : (500 : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) ≤
        (n : ℝ) * ((1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log 3) :=
      mul_le_mul_of_nonneg_right hge' hdenom.le
    linarith [log_two_gt, log_three_lt, log_six_lt, log_ten_lt, log_thirty_lt]
  have hn_le : n ≤ 500 := by exact_mod_cast hn_lt.le
  exact three_x_plus_five_one_circuit_exact_n_le_500 hc hn_le

end CollatzLab.ConditionalABC.Theorems
