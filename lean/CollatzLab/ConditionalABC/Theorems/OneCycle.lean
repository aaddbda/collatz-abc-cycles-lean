/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Interfaces.Family383
public import CollatzLab.ConditionalABC.Core.CycleEquation
public import CollatzLab.ConditionalABC.Core.RadicalBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Conditional Explicit Bounds for Generalized `qx + d` 1-Circuits

This module proves explicit upper bounds on the odd run length `n` and minimum element `x` of any
generalized `qx + d` 1-circuit (odd `q ≥ 3`, odd `d ≥ 1`, `gcd(q, d) = 1`) from the 3-term
`ParamABCInterface` and `EffectiveABCInterface`, with **zero exceptions** and **zero Baker**:

* `qx_one_circuit_bounds_of_param_abc`:
  for any `δ > 0` with `denom = (1 + δ) * log 2 - δ * log q > 0`,
  `n < (log C + (1 + δ) * log (2 * q * d) + δ * log (1 + d)) / denom`.
* `qx_one_circuit_bounds_of_effective_abc`: sets `δ = 1 / q`, using the elementary inequality
  `q < 2 ^ (q + 1)` to guarantee `denom > 0` for every odd `q ≥ 3`.
* `collatz_one_circuit_bounds_of_effective_abc` (`q = 3, d = 1, δ = 1`).
* `naive_three_term_abc_vacuous`: negative control documenting why applying `abc` directly to
  `A + B = C` without the 2-adic `u`-reduction / radical saving loses all contradiction strength.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Theorems

open CollatzLab.ConditionalABC.Interfaces
open CollatzLab.ConditionalABC.Core

/-- Explicit upper-bound formula for the odd-step count `n` of a `qx + d` 1-circuit under
`ParamABCInterface δ C`. -/
noncomputable def oneCycleMaxN (q d : ℕ) (δ C : ℝ) : ℝ :=
  (Real.log C + (1 + δ) * Real.log (2 * (q : ℝ) * (d : ℝ)) +
    δ * Real.log ((1 + d : ℕ) : ℝ)) /
    ((1 + δ) * Real.log 2 - δ * Real.log (q : ℝ))

/-- Main parameterized 1-circuit bound: applying `ParamABCInterface δ C` to the coprime triple
`(q ^ n, 2 ^ (n + b) - q ^ n, 2 ^ (n + b))` and combining with `u`-reduction and
`2 ^ (n + b) < (1 + d) * q ^ n` yields an explicit upper bound on `n` and `x`. -/
theorem qx_one_circuit_bounds_of_param_abc {δ C : ℝ} (h : ParamABCInterface δ C)
    {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b)
    (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log (q : ℝ)) :
    (n : ℝ) < oneCycleMaxN q d δ C ∧ x < d * q ^ n := by
  rcases qx_one_circuit_eq hc with ⟨hlt, _, _⟩
  rcases qx_one_circuit_u_eq hc with ⟨u, hu_pos, _, hu_eq⟩
  set Δ : ℕ := 2 ^ (n + b) - q ^ n
  have hΔ_pos : 1 ≤ Δ := by omega
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by have := hc.hq3; omega)
  have h2L_eq : q ^ n + Δ = 2 ^ (n + b) := by omega
  have hcop2q : Nat.Coprime 2 q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact (Nat.odd_iff.mpr hc.hq_odd).coprime_two_right
  have hcop : Nat.Coprime (q ^ n) Δ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (q ^ n) Δ = Nat.gcd (q ^ n) (Δ + q ^ n) := by
      rw [Nat.gcd_add_self_right]
    rw [h1, add_comm, h2L_eq]
    exact (hcop2q.symm.pow n (n + b)).gcd_eq_one
  have habc_app := h.bound (q ^ n) Δ (2 ^ (n + b)) hqn_pos hΔ_pos h2L_eq hcop
  have hrad_le : radical (q ^ n * Δ * 2 ^ (n + b)) ≤ 2 * q * Δ :=
    radical_q_two_mul_le (by have := hc.hq3; omega) n (n + b) hΔ_pos
  have hΔ_le : Δ ≤ d * 2 ^ b := by
    calc
      Δ ≤ Δ * u := Nat.le_mul_of_pos_right Δ hu_pos
      _ = d * (2 ^ b - 1) := hu_eq
      _ ≤ d * 2 ^ b := Nat.mul_le_mul_left d (Nat.sub_le _ _)
  have hrad_nat : radical (q ^ n * Δ * 2 ^ (n + b)) ≤ 2 * q * d * 2 ^ b := by
    calc
      radical (q ^ n * Δ * 2 ^ (n + b)) ≤ 2 * q * Δ := hrad_le
      _ ≤ 2 * q * (d * 2 ^ b) := Nat.mul_le_mul_left _ hΔ_le
      _ = 2 * q * d * 2 ^ b := by ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := hc.hq3; omega : 1 ≤ q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := hc.hd_odd; omega : 1 ≤ d)
  have hδ := h.delta_pos
  have hC := h.C_pos
  have hrad_R : (radical (q ^ n * Δ * 2 ^ (n + b)) : ℝ) ≤
      2 * (q : ℝ) * (d : ℝ) * (2 : ℝ) ^ b := by exact_mod_cast hrad_nat
  have hpow_rad : (radical (q ^ n * Δ * 2 ^ (n + b)) : ℝ) ^ (1 + δ) ≤
      (2 * (q : ℝ) * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ) :=
    Real.rpow_le_rpow (by positivity) hrad_R (by linarith)
  have h2L_le : (2 : ℝ) ^ (n + b) ≤
      C * (2 * (q : ℝ) * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ) := by
    have hcast : ((2 ^ (n + b) : ℕ) : ℝ) = (2 : ℝ) ^ (n + b) := Nat.cast_pow 2 (n + b)
    rw [← hcast]
    exact le_trans habc_app (mul_le_mul_of_nonneg_left hpow_rad hC.le)
  have hup_R : (2 : ℝ) ^ (n + b) < ((1 + d : ℕ) : ℝ) * (q : ℝ) ^ n := by
    exact_mod_cast qx_one_circuit_two_pow_b_lt hc
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  -- Cancel 2 ^ b to obtain 2 ^ n ≤ C * (2 * q * d) ^ (1 + δ) * (2 ^ b) ^ δ
  have hsplit : (2 * (q : ℝ) * (d : ℝ) * (2 : ℝ) ^ b) ^ (1 + δ) =
      (2 * (q : ℝ) * (d : ℝ)) ^ (1 + δ) * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_add h2b_pos, Real.rpow_one]
  rw [hsplit, pow_add] at h2L_le
  have h2n_le : (2 : ℝ) ^ n ≤
      C * (2 * (q : ℝ) * (d : ℝ)) ^ (1 + δ) * ((2 : ℝ) ^ b) ^ δ := by
    nlinarith
  -- Bound (2 ^ b) ^ δ using 2 ^ b < (1 + d) * q ^ n / 2 ^ n
  have h2b_lt : (2 : ℝ) ^ b < ((1 + d : ℕ) : ℝ) * (q : ℝ) ^ n / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ h2n_pos]
    rw [pow_add] at hup_R
    linarith
  have h2b_rpow : ((2 : ℝ) ^ b) ^ δ <
      (((1 + d : ℕ) : ℝ) * (q : ℝ) ^ n / (2 : ℝ) ^ n) ^ δ :=
    Real.rpow_lt_rpow h2b_pos.le h2b_lt hδ
  have hcomb : (2 : ℝ) ^ n <
      C * (2 * (q : ℝ) * (d : ℝ)) ^ (1 + δ) *
      (((1 + d : ℕ) : ℝ) * (q : ℝ) ^ n / (2 : ℝ) ^ n) ^ δ :=
    lt_of_le_of_lt h2n_le (mul_lt_mul_of_pos_left h2b_rpow (by positivity))
  -- Take logarithms
  have hlog := Real.log_lt_log h2n_pos hcomb
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC.ne' (by positivity),
    Real.log_rpow (by positivity),
    Real.log_rpow (by positivity),
    Real.log_div (by positivity) h2n_pos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  have hlog2qd : Real.log (2 * (q : ℝ)) + Real.log (d : ℝ) =
      Real.log (2 * (q : ℝ) * (d : ℝ)) :=
    (Real.log_mul (by positivity) hd_pos.ne').symm
  have hlog_dqn : Real.log (((1 + d : ℕ) : ℝ) * (q : ℝ) ^ n) =
      Real.log ((1 + d : ℕ) : ℝ) + (n : ℝ) * Real.log (q : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [hlog2qd, hlog_dqn] at hlog
  have hn_lt : (n : ℝ) < oneCycleMaxN q d δ C := by
    unfold oneCycleMaxN
    rw [lt_div_iff₀ hdenom]
    linarith
  exact ⟨hn_lt, qx_one_circuit_x_lt hc⟩

/-- Universal `EffectiveABCInterface` bound for every odd `q ≥ 3` and odd `d ≥ 1` (`gcd(q, d)=1`):
setting `δ = 1 / q` ensures `(1 + δ) * log 2 - δ * log q > 0` via `q < 2 ^ (q + 1)`. -/
theorem qx_one_circuit_bounds_of_effective_abc (h : EffectiveABCInterface)
    {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    let δ : ℝ := 1 / (q : ℝ)
    let denom : ℝ := (1 + δ) * Real.log 2 - δ * Real.log (q : ℝ)
    0 < denom ∧
    (n : ℝ) < (Real.log (cutoff δ : ℝ) + (1 + δ) * Real.log (2 * (q : ℝ) * (d : ℝ)) +
      δ * Real.log ((1 + d : ℕ) : ℝ)) / denom ∧
    x < d * q ^ n := by
  intro δ denom
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := hc.hq3; omega : 1 ≤ q)
  have hδ_pos : 0 < δ := by positivity
  have hlt_pow : q < 2 ^ (q + 1) := by
    calc q < 2 ^ q := Nat.lt_two_pow_self
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog_lt : Real.log (q : ℝ) < ((q + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hR : (q : ℝ) < (2 : ℝ) ^ (q + 1) := by exact_mod_cast hlt_pow
    have hl := Real.log_lt_log hq_pos hR
    rwa [Real.log_pow] at hl
  have hdenom : 0 < denom := by
    have hq_mul : (q : ℝ) * denom = ((q + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (q : ℝ) := by
      dsimp [denom, δ]; push_cast; field_simp
    have hpos : 0 < (q : ℝ) * denom := by linarith
    exact (mul_pos_iff_of_pos_left hq_pos).mp hpos
  have hb := qx_one_circuit_bounds_of_param_abc (h.toParam hδ_pos) hc hdenom
  exact ⟨hdenom, hb.1, hb.2⟩

/-- Specialized `3x+1` 1-circuit bound under `EffectiveABCInterface` with `δ = 1`. -/
theorem collatz_one_circuit_bounds_of_effective_abc (h : EffectiveABCInterface)
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b) :
    (n : ℝ) < (Real.log (cutoff 1 : ℝ) + 2 * Real.log 6 + Real.log 2) /
      (2 * Real.log 2 - Real.log 3) ∧
    x < 3 ^ n := by
  have hdenom : 0 < (1 + (1 : ℝ)) * Real.log 2 - (1 : ℝ) * Real.log (3 : ℝ) := by
    have h1 : Real.log (3 : ℝ) < Real.log (4 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hb := qx_one_circuit_bounds_of_param_abc (h.toParam one_pos) hc hdenom
  refine ⟨?_, ?_⟩
  · have := hb.1
    unfold oneCycleMaxN at this
    norm_num at this ⊢
    exact this
  · simpa using hb.2

/-- Specialized `3x+1` 1-circuit bound under `ParamABCInterface δ C`. -/
theorem collatz_one_circuit_bounds_of_param_abc {δ C : ℝ} (h : ParamABCInterface δ C)
    {x n b : ℕ} (hc : IsQxOneCircuit 3 1 x n b)
    (hdenom : 0 < (1 + δ) * Real.log 2 - δ * Real.log 3) :
    (n : ℝ) < (Real.log C + (1 + δ) * Real.log 6 + δ * Real.log 2) /
      ((1 + δ) * Real.log 2 - δ * Real.log 3) ∧
    x < 3 ^ n := by
  have hb := qx_one_circuit_bounds_of_param_abc h hc (by simpa using hdenom)
  refine ⟨?_, ?_⟩
  · have := hb.1
    unfold oneCycleMaxN at this
    norm_num at this ⊢
    exact this
  · simpa using hb.2

/-- Negative control: applying `abc` naively to a trivial coprime decomposition `1 + 2^L = 2^L + 1`
gives a right-hand side strictly larger than the left-hand side for every `δ > 0` and `C ≥ 1`,
illustrating why the 2-adic `u`-reduction (or radical saving) is essential. -/
theorem naive_three_term_abc_vacuous {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (L : ℕ) :
    ((2 ^ L + 1 : ℕ) : ℝ) ≤ C * ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) := by
  have h1 : (1 : ℝ) ≤ ((2 ^ L + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 ^ L))
  have hpow : ((2 ^ L + 1 : ℕ) : ℝ) ≤ ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) := by
    calc ((2 ^ L + 1 : ℕ) : ℝ) = ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  calc ((2 ^ L + 1 : ℕ) : ℝ) ≤ ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) := hpow
    _ = 1 * ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) := (one_mul _).symm
    _ ≤ C * ((2 ^ L + 1 : ℕ) : ℝ) ^ (1 + δ) := mul_le_mul_of_nonneg_right hC (by positivity)

end CollatzLab.ConditionalABC.Theorems
