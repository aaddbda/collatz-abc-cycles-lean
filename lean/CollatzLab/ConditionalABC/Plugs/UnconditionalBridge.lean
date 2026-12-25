/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Theorems.OneCycle
public import CollatzLab.ConditionalABC.Theorems.GenQxPlusD
public import CollatzLab.ConditionalABC.Theorems.MCycle
public import CollatzLab.ConditionalABC.Theorems.CombinedBound

/-!
# Single-Line `import` Unconditional Upgrade Bridge

This module provides pure functorial upgrade wrappers that turn any future certified instance of
`EffectiveABCInterface` or `SharpHigherABCInterface` (for example from `openai/math` Family 383
after traditional human peer review completes) into unconditional theorems **without modifying
any proof module**.

## Single-Line Activation Template (Disabled Pending Human Peer Review)

Once `openai/math` Family 383 is added as a `lake` dependency and peer-reviewed, uncommenting the
block below upgrades every conditional bound in this package automatically:

```lean
-- import OAI.NumberTheory.ABC.Effective
-- import OAI.NumberTheory.Vojta.Unbounded
--
-- def family383EffectiveABC :
--     CollatzLab.ConditionalABC.Interfaces.EffectiveABCInterface where
--   log_radical_bound := OAI.NumberTheory.ABC.Effective.log_radical_bound
--   explicit_abc_bound := OAI.NumberTheory.ABC.Effective.explicit_abc_bound
--
-- def family383SharpHigherABC :
--     CollatzLab.ConditionalABC.Interfaces.SharpHigherABCInterface where
--   sharp_higher_abc := OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
--
-- theorem collatz_one_circuit_bounds_unconditional :=
--   upgradeOneCycle family383EffectiveABC
```
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Plugs

open CollatzLab.ConditionalABC.Interfaces
open CollatzLab.ConditionalABC.Core
open CollatzLab.ConditionalABC.Theorems

/-- Functorial upgrade for generalized `qx + d` 1-circuit bounds under `EffectiveABCInterface`. -/
theorem upgradeOneCycle (h : EffectiveABCInterface)
    {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    let δ : ℝ := 1 / (q : ℝ)
    let denom : ℝ := (1 + δ) * Real.log 2 - δ * Real.log (q : ℝ)
    0 < denom ∧
    (n : ℝ) < (Real.log (cutoff δ : ℝ) + (1 + δ) * Real.log (2 * (q : ℝ) * (d : ℝ)) +
      δ * Real.log ((1 + d : ℕ) : ℝ)) / denom ∧
    x < d * q ^ n :=
  qx_one_circuit_bounds_of_effective_abc h hc

/-- Functorial upgrade for `3x+1` split combined bound under `EffectiveABCInterface`. -/
theorem upgradeCombined3x1 (h : EffectiveABCInterface)
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 1) ∨
    (1000 < x ∧ x < 3 ^ n ∧
      (n : ℝ) < (Real.log (cutoff 1 : ℝ) + 2 * Real.log 6 + Real.log 2) /
        (2 * Real.log 2 - Real.log 3)) :=
  collatz_one_circuit_effective_abc_split h hc

/-- Functorial upgrade for `5x+1` combined bound under `ParamABCInterface (1 / 2) C`. -/
theorem upgradeCombined5x1 {C : ℝ} (h : ParamABCInterface (1 / 2 : ℝ) C)
    (hC : C ≤ (10 : ℝ) ^ (45 : ℕ))
    {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨
    (x = 13 ∧ n = 3 ∧ b = 4) ∨
    (500 < x ∧ x < 5 ^ n ∧ (n : ℝ) < 500) :=
  five_x_plus_one_exact_one_circuits_of_param_abc_le_500 h hC hc

/-- Functorial upgrade for fixed-`m` generic `qx + d` cycle finiteness under
`SharpHigherABCInterface`. -/
theorem upgradeMCycle (h : SharpHigherABCInterface) (q d m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (P : MvPolynomial (Fin (2 * m + 1)) ℚ) (Lmax : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ (x ks bs : Fin m → ℕ) (hc : IsQxMCycle q d m x ks bs),
        MvPolynomial.aeval
          ((fun j => (qxMCycleTuple q d m hc.hm x ks bs j : ℚ)) ∘ Fin.castSucc) P ≠ 0 →
        (∀ i, x ⟨0, hc.hm⟩ ≤ x i) →
        (qxMCycleL ks bs : ℝ) < Lmax :=
  qx_mcycle_generic_bounded_of_sharp_higher_abc h q d m hm hε hε1

/-- Functorial upgrade for zero-gap complete `3x+1` classification (all `x : ℕ`). -/
theorem upgradeComplete3x1 {C : ℝ} (h : ParamABCInterface (1 / 2 : ℝ) C)
    (hC : C ≤ (10 : ℝ) ^ (200 : ℕ)) {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    x = 1 ∧ n = 1 ∧ b = 1 :=
  collatz_no_nontrivial_one_circuit_complete h hC hc

/-- Functorial upgrade for zero-gap complete `5x+1` classification (all `x : ℕ`). -/
theorem upgradeComplete5x1 {C : ℝ} (h : ParamABCInterface (1 / 2 : ℝ) C)
    (hC : C ≤ (10 : ℝ) ^ (45 : ℕ)) {x n b : ℕ} (hc : IsQxOneCircuit 5 1 x n b) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨ (x = 13 ∧ n = 3 ∧ b = 4) :=
  five_x_plus_one_exact_one_circuits_complete h hC hc

/-- Functorial upgrade for zero-gap complete `3x+5` classification (all `x : ℕ`). -/
theorem upgradeComplete3x5 {C : ℝ} (h : ParamABCInterface (1 / 2 : ℝ) C)
    (hC : C ≤ (10 : ℝ) ^ (100 : ℕ)) {x n b : ℕ} (hc : IsQxOneCircuit 3 5 x n b) :
    (x = 1 ∧ n = 1 ∧ b = 2) ∨ (x = 5 ∧ n = 1 ∧ b = 1) ∨ (x = 19 ∧ n = 3 ∧ b = 2) :=
  three_x_plus_five_exact_one_circuits_complete h hC hc

/-- Functorial upgrade for the `m = 2` branch dichotomy (`m' = 1` reduction vs. genuine 2-cycle
with unconditional 62-subsum non-vanishing). -/
theorem upgradeTwoCycleDichotomy {q d : ℕ} {δ C ε C_h : ℝ}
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
            ε * Real.log (2 * d : ℝ) + C_h) / ((1 - ε) * Real.log 2))) :=
  qx_two_cycle_branch_dichotomy h1 h2 hε1 hdenom hc hmin

end CollatzLab.ConditionalABC.Plugs
