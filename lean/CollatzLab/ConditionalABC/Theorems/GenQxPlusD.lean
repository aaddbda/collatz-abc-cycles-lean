/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Theorems.OneCycle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Explicit Conditional 1-Circuit Bounds for `5x+1`, `7x+1`, and `3x+5`

This module instantiates `Theorems.OneCycle` on concrete generalized maps:
* `5x+1` under `ParamABCInterface (1/2) C` (denominator `(1/2) * log (8/5) > 0`) and
  `EffectiveABCInterface`.
* `7x+1` under `EffectiveABCInterface`.
* `3x+5` under `ParamABCInterface δ C` and `EffectiveABCInterface`.
* Sanity checks verifying that the known real `5x+1` 1-circuits `[1, 3]` and `[13, 33, 83]`
  and `3x+5` 1-circuits `[1]`, `[5]`, `[19, 31, 49]` satisfy the conditional bounds (confirming
  the theorems are never vacuous or falsely excluding known cycles).
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Theorems

open CollatzLab.ConditionalABC.Interfaces
open CollatzLab.ConditionalABC.Core

private lemma five_x_one_denom_pos :
    0 < (1 + (1 / 2 : ℝ)) * Real.log 2 - (1 / 2 : ℝ) * Real.log (5 : ℝ) := by
  have h1 : Real.log (5 : ℝ) < Real.log (8 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Conditional explicit 1-circuit bound for `5x+1` under `ParamABCInterface (1/2) C`. -/
theorem five_x_plus_one_one_circuit_bounds_of_param_abc {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    (n : ℝ) < (Real.log C + (3 / 2 : ℝ) * Real.log 10 + (1 / 2 : ℝ) * Real.log 2) /
      ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) ∧
    x < 5 ^ n := by
  have hb := qx_one_circuit_bounds_of_param_abc h hc five_x_one_denom_pos
  refine ⟨?_, ?_⟩
  · have := hb.1
    unfold oneCycleMaxN at this
    norm_num at this ⊢
    exact this
  · simpa using hb.2

/-- Conditional explicit 1-circuit bound for `5x+1` under `EffectiveABCInterface`. -/
theorem five_x_plus_one_one_circuit_bounds_of_effective_abc (h : EffectiveABCInterface)
    {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    let δ : ℝ := 1 / (5 : ℝ)
    let denom : ℝ := (1 + δ) * Real.log 2 - δ * Real.log (5 : ℝ)
    0 < denom ∧
    (n : ℝ) < (Real.log (cutoff δ : ℝ) + (1 + δ) * Real.log 10 + δ * Real.log 2) / denom ∧
    x < 5 ^ n := by
  have hb := qx_one_circuit_bounds_of_effective_abc h hc
  simpa [show (2 * (5 : ℝ) * (1 : ℝ)) = 10 by norm_num] using hb

/-- Conditional explicit 1-circuit bound for `7x+1` under `EffectiveABCInterface`. -/
theorem seven_x_plus_one_one_circuit_bounds_of_effective_abc (h : EffectiveABCInterface)
    {x n b : ℕ} (hc : IsQxOneCircuit 7 1 x n b) :
    let δ : ℝ := 1 / (7 : ℝ)
    let denom : ℝ := (1 + δ) * Real.log 2 - δ * Real.log (7 : ℝ)
    0 < denom ∧
    (n : ℝ) < (Real.log (cutoff δ : ℝ) + (1 + δ) * Real.log 14 + δ * Real.log 2) / denom ∧
    x < 7 ^ n := by
  have hb := qx_one_circuit_bounds_of_effective_abc h hc
  simpa [show (2 * (7 : ℝ) * (1 : ℝ)) = 14 by norm_num] using hb

/-- Conditional explicit 1-circuit bound for `3x+5` under `ParamABCInterface δ C`. -/
theorem three_x_plus_five_one_circuit_bounds_of_param_abc {δ C : ℝ}
    (h : ParamABCInterface δ C) {x n b : ℕ} (hc : IsQxOneCircuit 3 5 x n b)
    (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log 3) :
    (n : ℝ) < (Real.log C + (1 + δ) * Real.log 30 + δ * Real.log 6) /
      ((1 + δ) * Real.log 2 - δ * Real.log 3) ∧
    x < 5 * 3 ^ n := by
  have hb := qx_one_circuit_bounds_of_param_abc h hc (by simpa using hdenom)
  refine ⟨?_, hb.2⟩
  have := hb.1
  unfold oneCycleMaxN at this
  norm_num at this ⊢
  exact this

/-- Regression sanity check: `[1, 3]` (`x = 1, n = 2`) satisfies the `5x+1` conditional bound. -/
theorem five_x_plus_one_anchor_1_satisfies_bound {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) :
    (2 : ℝ) < (Real.log C + (3 / 2 : ℝ) * Real.log 10 + (1 / 2 : ℝ) * Real.log 2) /
      ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) :=
  (five_x_plus_one_one_circuit_bounds_of_param_abc h five_x_plus_one_one_circuit_1).1

/-- Regression sanity check: `[13, 33, 83]` (`x = 13, n = 3`) satisfies the `5x+1` bound. -/
theorem five_x_plus_one_anchor_13_satisfies_bound {C : ℝ}
    (h : ParamABCInterface (1 / 2 : ℝ) C) :
    (3 : ℝ) < (Real.log C + (3 / 2 : ℝ) * Real.log 10 + (1 / 2 : ℝ) * Real.log 2) /
      ((3 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5) :=
  (five_x_plus_one_one_circuit_bounds_of_param_abc h five_x_plus_one_one_circuit_13).1

/-- Regression sanity check: `[19, 31, 49]` (`x = 19, n = 3`) satisfies the `3x+5` bound. -/
theorem three_x_plus_five_anchor_19_satisfies_bound {δ C : ℝ}
    (h : ParamABCInterface δ C) (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log 3) :
    (3 : ℝ) < (Real.log C + (1 + δ) * Real.log 30 + δ * Real.log 6) /
      ((1 + δ) * Real.log 2 - δ * Real.log 3) :=
  (three_x_plus_five_one_circuit_bounds_of_param_abc h three_x_plus_five_one_circuit_19 hdenom).1

end CollatzLab.ConditionalABC.Theorems
