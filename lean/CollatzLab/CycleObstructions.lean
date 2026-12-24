/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.CycleBounds1M
import all CollatzLab.SimonsDeWeger
import all CollatzLab.CycleBounds1M
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Cycle Arithmetic Obstructions and Baker-Ready Linear Forms

This module advances Track 2 (`CYC-6`) with three classes of unconditional cycle obstructions
building on Round 10's `M = 1179648` kernel convergence threshold:
1. **3-Adic Cycle Non-Divisibility**: `cycle_not_dvd_three` and `mcycle_valley_coprime_six` prove
   that no element of any `collatzT` periodic orbit is divisible by `3`, so every `m`-cycle
   valley is coprime to `6`.
2. **2-Adic Odd-Run Obstruction & Astronomical Valley Bounds**: proves `2 ^ r_i ∣ (x_i + 1)`
   for every `m`-cycle valley `x_i`, yielding `2 ^ 190537 - 1 ≤ x` for non-trivial 1-circuits
   and `∃ i, 2 ^ 47635 - 1 ≤ x i` for `m ≤ 4` (`2^6612 - 1` for `m ≤ 12`, `m ≤ 72`).
3. **Baker-Ready Logarithmic Linear Forms**: formalizes strict real logarithmic inequalities
   `mcycle_linear_form_bound`, `mcycle_min_lt_inv_linear_form` (Simons-de Weger Eq. 7),
   `steiner_linear_form_exp_bound`, and `eliahou_linear_form_bound`.
-/

public section

namespace CollatzLab

/-! ## 1. 3-Adic Non-Divisibility of Periodic Orbits -/

lemma collatzT_odd_mod3 {n : ℕ} (hn : n % 2 = 1) : collatzT n % 3 = 2 := by
  have h : collatzT n = (3 * n + 1) / 2 := collatzT_odd hn
  rw [h]
  omega

lemma cycle_has_odd_elem {x N : ℕ} (hc : IsCollatzCycle x N) :
    ∃ j < N, (collatzT^[j] x) % 2 = 1 := by
  by_contra hnone
  push Not at hnone
  have hev : ∀ j < N, (collatzT^[j] x) % 2 = 0 := fun j hj => by
    have := hnone j hj
    omega
  have hrun := collatzT_even_run x N hev N (le_refl N)
  rw [hc.period] at hrun
  have hpow : 2 ≤ 2 ^ N := by
    have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hc.hN
    simpa using this
  have hx1 := hc.hx
  nlinarith

/-- No element of any compressed Collatz periodic orbit is divisible by `3`. -/
theorem cycle_not_dvd_three {x N : ℕ} (hc : IsCollatzCycle x N) : ¬ (3 ∣ x) := by
  intro hd3
  let S : Finset ℕ := (Finset.range N).filter (fun j => (collatzT^[j] x) % 2 = 1)
  have hne : S.Nonempty := by
    obtain ⟨j, hj, hodd⟩ := cycle_has_odd_elem hc
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hodd⟩⟩
  set j0 := S.max' hne
  have hj0_mem : j0 ∈ S := S.max'_mem hne
  have hj0_lt : j0 < N := (Finset.mem_filter.mp hj0_mem).1 |> Finset.mem_range.mp
  have hj0_odd : (collatzT^[j0] x) % 2 = 1 := (Finset.mem_filter.mp hj0_mem).2
  set d := N - 1 - j0
  have hev : ∀ t < d, (collatzT^[t] (collatzT^[j0 + 1] x)) % 2 = 0 := by
    intro t ht
    rw [← Function.iterate_add_apply, add_comm t (j0 + 1)]
    have hlt : j0 + 1 + t < N := by omega
    by_contra hodd_ne
    have hodd : (collatzT^[j0 + 1 + t] x) % 2 = 1 := by omega
    have hmem : j0 + 1 + t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hodd⟩
    have hle := Finset.le_max' S (j0 + 1 + t) hmem
    change j0 + 1 + t ≤ j0 at hle
    omega
  have hrun := collatzT_even_run (collatzT^[j0 + 1] x) d hev d (le_refl d)
  have hN_eq : d + (j0 + 1) = N := by omega
  have hiter_N : collatzT^[d] (collatzT^[j0 + 1] x) = x := by
    rw [← Function.iterate_add_apply, hN_eq, hc.period]
  rw [hiter_N] at hrun
  have hstep : collatzT (collatzT^[j0] x) = 2 ^ d * x := by
    rw [← Function.iterate_succ_apply' collatzT j0]
    exact hrun.symm
  have hdvd_step : 3 ∣ collatzT (collatzT^[j0] x) := by
    rw [hstep]
    exact dvd_mul_of_dvd_right hd3 (2 ^ d)
  have hmod2 := collatzT_odd_mod3 hj0_odd
  omega

private lemma mcycle_block_seq {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (i : Fin m) :
    ∀ k : ℕ, collatzT^[∑ t ∈ Finset.range k,
        (r ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩ +
          s ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩)] (x i) =
      x ⟨(i.val + k) % m, Nat.mod_lt _ hc.hm⟩
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, Function.iterate_zero, id_eq, add_zero]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt i.isLt).symm
  | k + 1 => by
    have hord : (∑ t ∈ Finset.range (k + 1),
        (r ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩ +
          s ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩)) =
        (s ⟨(i.val + k) % m, Nat.mod_lt _ hc.hm⟩ +
          r ⟨(i.val + k) % m, Nat.mod_lt _ hc.hm⟩) +
        ∑ t ∈ Finset.range k,
          (r ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩ +
            s ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩) := by
      rw [Finset.sum_range_succ]
      ring
    rw [hord, Function.iterate_add_apply, mcycle_block_seq hc i k, Function.iterate_add_apply]
    rw [hc.transition ⟨(i.val + k) % m, Nat.mod_lt _ hc.hm⟩]
    congr 1
    ext
    simp only [Nat.mod_add_mod, add_assoc]

private lemma mcycle_valley_is_cycle {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (i : Fin m) :
    IsCollatzCycle (x i) (mCycleLen r s) where
  hx := hc.hx i
  hN := by
    have h0 : r ⟨0, hc.hm⟩ + s ⟨0, hc.hm⟩ ≤ mCycleLen r s :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (r j + s j))
        (Finset.mem_univ (⟨0, hc.hm⟩ : Fin m))
    have hr1 := hc.hr ⟨0, hc.hm⟩
    have hs1 := hc.hs ⟨0, hc.hm⟩
    omega
  period := by
    have hseq := mcycle_block_seq hc i m
    have hidx : (⟨(i.val + m) % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = i := by
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hidx] at hseq
    have hsum : (∑ t ∈ Finset.range m,
        (r ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩ +
          s ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩)) = mCycleLen r s := by
      dsimp [mCycleLen]
      rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ =>
        r ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩ +
          s ⟨(i.val + t) % m, Nat.mod_lt _ hc.hm⟩)]
      refine Fintype.sum_equiv
        { toFun := fun t => ⟨(i.val + t.val) % m, Nat.mod_lt _ hc.hm⟩
          invFun := fun u => ⟨(u.val + m - i.val % m) % m, Nat.mod_lt _ hc.hm⟩
          left_inv := fun t => by
            ext
            dsimp
            have hi : i.val < m := i.isLt
            have ht : t.val < m := t.isLt
            rw [Nat.mod_eq_of_lt hi]
            by_cases hsum_lt : i.val + t.val < m
            · rw [Nat.mod_eq_of_lt hsum_lt]
              have hsub : i.val + t.val + m - i.val = t.val + m := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
            · have hsum_ge : m ≤ i.val + t.val := by omega
              have hlt : i.val + t.val - m < m := by omega
              have hmod : (i.val + t.val) % m = i.val + t.val - m := by
                have heq : i.val + t.val = (i.val + t.val - m) + m := by omega
                conv_lhs => rw [heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              rw [hmod]
              have hsub : i.val + t.val - m + m - i.val = t.val := by omega
              rw [hsub, Nat.mod_eq_of_lt ht]
          right_inv := fun u => by
            ext
            dsimp
            have hi : i.val < m := i.isLt
            have hu : u.val < m := u.isLt
            rw [Nat.mod_eq_of_lt hi]
            by_cases hui : u.val < i.val
            · have hlt : u.val + m - i.val < m := by omega
              rw [Nat.mod_eq_of_lt hlt]
              have hsum : i.val + (u.val + m - i.val) = u.val + m := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
            · have heq : u.val + m - i.val = (u.val - i.val) + m := by omega
              have hlt : u.val - i.val < m := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              have hsum : i.val + (u.val - i.val) = u.val := by omega
              rw [hsum, Nat.mod_eq_of_lt hu] }
        _ _ fun _ => rfl
    rwa [hsum] at hseq

/-- Every local minimum (valley) `x i` of an `m`-cycle is coprime to `6`. -/
theorem mcycle_valley_coprime_six {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (i : Fin m) : Nat.Coprime (x i) 6 := by
  have hodd : x i % 2 = 1 := by simpa using hc.odd_steps i 0 (hc.hr i)
  have hcyc := mcycle_valley_is_cycle hc i
  have hnd3 : ¬ (3 ∣ x i) := cycle_not_dvd_three hcyc
  have hnd2 : ¬ (2 ∣ x i) := by omega
  have hcop2 : Nat.Coprime 2 (x i) := Nat.prime_two.coprime_iff_not_dvd.mpr hnd2
  have hcop3 : Nat.Coprime 3 (x i) := Nat.prime_three.coprime_iff_not_dvd.mpr hnd3
  have hcop6 : Nat.Coprime (2 * 3) (x i) := hcop2.mul_left hcop3
  simpa using hcop6.symm

/-! ## 2. 2-Adic Odd-Run Obstruction & Astronomical Valley Lower Bounds -/

/-- Along `a` consecutive odd `collatzT` steps from `x`, `2 ^ a ∣ (x + 1)`. -/
theorem collatzT_odd_run_dvd {x a : ℕ} (hodd : ∀ j < a, (collatzT^[j] x) % 2 = 1) :
    2 ^ a ∣ (x + 1) ∧ 2 ^ a * (collatzT^[a] x + 1) = 3 ^ a * (x + 1) := by
  have heq := collatzT_odd_run x a hodd a (le_refl a)
  have hdvd : 2 ^ a ∣ 3 ^ a * (x + 1) := ⟨collatzT^[a] x + 1, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) :=
    (by decide : Nat.Coprime 2 3).pow a a
  exact ⟨hcop.dvd_of_dvd_mul_left hdvd, heq⟩

/-- Every `m`-cycle valley `x i` satisfies `2 ^ (r i) ∣ (x i + 1)` and `2 ^ (r i) - 1 ≤ x i`. -/
theorem mcycle_valley_ge_two_pow {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (i : Fin m) :
    2 ^ (r i) ∣ (x i + 1) ∧ 2 ^ (r i) - 1 ≤ x i := by
  obtain ⟨hdvd, _⟩ := collatzT_odd_run_dvd (hc.odd_steps i)
  have hx1 := hc.hx i
  have hle : 2 ^ (r i) ≤ x i + 1 := Nat.le_of_dvd (by omega) hdvd
  exact ⟨hdvd, by omega⟩

/-- Pigeonhole valley obstruction: some valley in any `m`-cycle satisfies
`2 ^ ⌈mCycleOddSteps r / m⌉ - 1 ≤ x i`. -/
theorem mcycle_exists_valley_ge_avg {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) :
    ∃ i : Fin m, 2 ^ ((mCycleOddSteps r + m - 1) / m) - 1 ≤ x i := by
  have hm := hc.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) r hne
  have hsum : mCycleOddSteps r ≤ m * r i := by
    calc
      mCycleOddSteps r = ∑ j ∈ (Finset.univ : Finset (Fin m)), r j := rfl
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)), r i :=
          Finset.sum_le_sum fun j _ => himax j (Finset.mem_univ _)
      _ = m * r i := by simp
  have hdiv : (mCycleOddSteps r + m - 1) / m ≤ r i := by
    have hlt : mCycleOddSteps r + m - 1 < (r i + 1) * m := by
      have hpos : 1 ≤ mCycleOddSteps r + m := by omega
      zify [hpos]
      nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hlt)
  have hpow : 2 ^ ((mCycleOddSteps r + m - 1) / m) ≤ 2 ^ (r i) :=
    Nat.pow_le_pow_right (by omega) hdiv
  have hge := (mcycle_valley_ge_two_pow hc i).2
  exact ⟨i, le_trans (Nat.sub_le_sub_right hpow 1) hge⟩

private lemma two_pow_sub_one_mono {k a x : ℕ} (hka : k ≤ a) (hle : 2 ^ a - 1 ≤ x) :
    2 ^ k - 1 ≤ x :=
  le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hka) 1) hle

/-- Astronomical valley bound for non-trivial 1-circuits: `2 ^ 190537 - 1 ≤ x`. -/
theorem steiner_nontrivial_1circuit_min_ge {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) : 2 ^ 190537 - 1 ≤ x := by
  have ha := (steiner_nontrivial_1circuit_ge_190537 hc hnt).1
  obtain ⟨hdvd, _⟩ := collatzT_odd_run_dvd hc.odd_steps
  have hx1 := hc.hx
  have hle : 2 ^ a ≤ x + 1 := Nat.le_of_dvd (by omega) hdvd
  exact two_pow_sub_one_mono ha (Nat.sub_le_of_le_add (by omega))

/-- For `1 ≤ m ≤ 4`, any non-trivial `m`-cycle has a valley `x i ≥ 2 ^ 47635 - 1`. -/
theorem simons_de_weger_mcycle_le_4_exists_ge {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm4 : m ≤ 4)
    (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∃ i : Fin m, 2 ^ 47635 - 1 ≤ x i := by
  have hm := hc.hm
  have hk := (simons_de_weger_mcycle_le_4 hc hm4 hnt).1
  obtain ⟨i, hi⟩ := mcycle_exists_valley_ge_avg hc
  have havg : 47635 ≤ (mCycleOddSteps r + m - 1) / m := by
    have hlt : 47635 * m ≤ mCycleOddSteps r + m - 1 := by
      have hpos : 1 ≤ mCycleOddSteps r + m := by omega
      zify [hpos]
      nlinarith
    exact (Nat.le_div_iff_mul_le hm).mpr hlt
  exact ⟨i, two_pow_sub_one_mono havg hi⟩

/-- For `1 ≤ m ≤ 12`, any non-trivial `m`-cycle has a valley `x i ≥ 2 ^ 6612 - 1`. -/
theorem simons_de_weger_mcycle_le_12_exists_ge {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm12 : m ≤ 12)
    (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∃ i : Fin m, 2 ^ 6612 - 1 ≤ x i := by
  have hm := hc.hm
  have hk := (simons_de_weger_mcycle_le_12 hc hm12 hnt).1
  obtain ⟨i, hi⟩ := mcycle_exists_valley_ge_avg hc
  have havg : 6612 ≤ (mCycleOddSteps r + m - 1) / m := by
    have hlt : 6612 * m ≤ mCycleOddSteps r + m - 1 := by
      have hpos : 1 ≤ mCycleOddSteps r + m := by omega
      zify [hpos]
      nlinarith
    exact (Nat.le_div_iff_mul_le hm).mpr hlt
  exact ⟨i, two_pow_sub_one_mono havg hi⟩

/-- For `1 ≤ m ≤ 72`, any non-trivial `m`-cycle has a valley `x i ≥ 2 ^ 217 - 1`. -/
theorem simons_de_weger_mcycle_le_72_exists_ge {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm72 : m ≤ 72)
    (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∃ i : Fin m, 2 ^ 217 - 1 ≤ x i := by
  have hm := hc.hm
  have hk := (simons_de_weger_mcycle_le_72 hc hm72 hnt).1
  obtain ⟨i, hi⟩ := mcycle_exists_valley_ge_avg hc
  have havg : 217 ≤ (mCycleOddSteps r + m - 1) / m := by
    have hlt : 217 * m ≤ mCycleOddSteps r + m - 1 := by
      have hpos : 1 ≤ mCycleOddSteps r + m := by omega
      zify [hpos]
      nlinarith
    exact (Nat.le_div_iff_mul_le hm).mpr hlt
  exact ⟨i, two_pow_sub_one_mono havg hi⟩

/-! ## 3. Baker-Ready Real Logarithmic Linear-Form Bounds -/

/-- Exact Simons-de Weger linear-form bracket:
`0 < N * log 2 - K * log 3 < m / xmin`. -/
theorem mcycle_linear_form_bound {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    0 < (mCycleLen r s : ℝ) * Real.log 2 - (mCycleOddSteps r : ℝ) * Real.log 3 ∧
      (mCycleLen r s : ℝ) * Real.log 2 - (mCycleOddSteps r : ℝ) * Real.log 3 <
        (m : ℝ) / (xmin : ℝ) := by
  obtain ⟨hlo, hhi⟩ := simons_de_weger_mcycle_bounds hc hxmin hmin
  set K := mCycleOddSteps r
  set N := mCycleLen r s
  have hloR : (3 : ℝ) ^ K < (2 : ℝ) ^ N := by exact_mod_cast hlo
  have hhiR : (2 : ℝ) ^ N * (xmin : ℝ) ^ m < (3 : ℝ) ^ K * ((xmin : ℝ) + 1) ^ m := by
    exact_mod_cast hhi
  have hx_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hc.hm
  have hlog_lo := Real.log_lt_log (by positivity) hloR
  rw [Real.log_pow, Real.log_pow] at hlog_lo
  have hpos_lin : 0 < (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by linarith
  have hlog_hi := Real.log_lt_log (by positivity) hhiR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_hi
  have hratio : Real.log ((xmin : ℝ) + 1) - Real.log (xmin : ℝ) =
      Real.log (((xmin : ℝ) + 1) / (xmin : ℝ)) :=
    (Real.log_div (by positivity) (ne_of_gt hx_pos)).symm
  have hlt1 : Real.log (((xmin : ℝ) + 1) / (xmin : ℝ)) <
      (((xmin : ℝ) + 1) / (xmin : ℝ)) - 1 := by
    refine Real.log_lt_sub_one_of_pos (by positivity) ?_
    intro heq
    have h1 : (xmin : ℝ) + 1 = (xmin : ℝ) := (div_eq_one_iff_eq (ne_of_gt hx_pos)).mp heq
    linarith
  have hdiff_eq : ((xmin : ℝ) + 1) / (xmin : ℝ) - 1 = 1 / (xmin : ℝ) := by
    field_simp
    ring
  have hlt2 : Real.log ((xmin : ℝ) + 1) - Real.log (xmin : ℝ) < 1 / (xmin : ℝ) := by
    rw [hratio]
    exact lt_of_lt_of_eq hlt1 hdiff_eq
  have hm_lt : (m : ℝ) * (Real.log ((xmin : ℝ) + 1) - Real.log (xmin : ℝ)) <
      (m : ℝ) / (xmin : ℝ) := by
    have hm2 := mul_lt_mul_of_pos_left hlt2 hm_pos
    rw [mul_one_div] at hm2
    exact hm2
  have hlin_lt : (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
      (m : ℝ) * (Real.log ((xmin : ℝ) + 1) - Real.log (xmin : ℝ)) := by linarith
  exact ⟨hpos_lin, lt_trans hlin_lt hm_lt⟩

/-- Simons-de Weger (2005, Eq. 7): upper bound on `xmin` in terms of the inverse linear form
`m / (N log 2 - K log 3)`. -/
theorem mcycle_min_lt_inv_linear_form {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) <
      (m : ℝ) /
        ((mCycleLen r s : ℝ) * Real.log 2 - (mCycleOddSteps r : ℝ) * Real.log 3) := by
  obtain ⟨hpos, hlt⟩ := mcycle_linear_form_bound hc hxmin hmin
  have hx_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hmul : (xmin : ℝ) * ((mCycleLen r s : ℝ) * Real.log 2 -
      (mCycleOddSteps r : ℝ) * Real.log 3) < (m : ℝ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hx_pos).mp hlt
  exact (lt_div_iff₀ hpos).mpr hmul

/-- Baker-ready exponential 1-circuit linear-form bound:
`0 < (a + b) * log 2 - a * log 3 < 1 / (2 ^ a - 1)` with `a ≥ 190537`. -/
theorem steiner_linear_form_exp_bound {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) :
    0 < ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 ∧
      ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 <
        1 / ((2 ^ a - 1 : ℕ) : ℝ) ∧
      190537 ≤ a := by
  have ha_ge := (steiner_nontrivial_1circuit_ge_190537 hc hnt).1
  have hm := isMCycleOfOneCircuit_1m hc
  obtain ⟨hdvd, _⟩ := collatzT_odd_run_dvd hc.odd_steps
  have hx1 := hc.hx
  have hle_x : 2 ^ a - 1 ≤ x := by
    have hle : 2 ^ a ≤ x + 1 := Nat.le_of_dvd (by omega) hdvd
    exact Nat.sub_le_of_le_add (by omega)
  have hpow2 : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hc.ha
    simpa using this
  have hxmin : 1 ≤ 2 ^ a - 1 := by omega
  have hmin : ∀ _ : Fin 1, 2 ^ a - 1 ≤ x := fun _ => hle_x
  have hlin := mcycle_linear_form_bound hm hxmin hmin
  have hN : mCycleLen (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) = a + b := by
    simp [mCycleLen]
  have hK : mCycleOddSteps (fun _ : Fin 1 => a) = a := by
    simp [mCycleOddSteps]
  rw [hN, hK] at hlin
  simpa using And.intro hlin.1 (And.intro hlin.2 ha_ge)

/-- Unconditional Eliahou (1993) linear-form bound using `M = 1179648`:
`0 < N * log 2 - K * log 3 < K / (3 * 1179648)`. -/
theorem eliahou_linear_form_bound {x N : ℕ} (hc : IsCollatzCycle x N)
    (hnt : ¬ CollatzReachesOne x) :
    0 < (N : ℝ) * Real.log 2 - (oddStepCount N x : ℝ) * Real.log 3 ∧
      (N : ℝ) * Real.log 2 - (oddStepCount N x : ℝ) * Real.log 3 <
        (oddStepCount N x : ℝ) / (3 * 1179648 : ℝ) := by
  have hm : ∀ j < N, 1179648 ≤ collatzT^[j] x :=
    nontrivial_cycle_min_ge hc hnt collatzReachesOne_lt_1179648
  obtain ⟨hK1, hlo, hhi⟩ := eliahou_cycle_bounds hc (by omega) hm
  set K := oddStepCount N x
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hloR : (3 : ℝ) ^ K < (2 : ℝ) ^ N := by exact_mod_cast hlo
  have hhiR : (2 : ℝ) ^ N * (1179648 : ℝ) ^ K ≤ (3 * 1179648 + 1 : ℝ) ^ K := by
    exact_mod_cast hhi
  have hlog_lo := Real.log_lt_log (by positivity) hloR
  rw [Real.log_pow, Real.log_pow] at hlog_lo
  have hpos_lin : 0 < (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by linarith
  have hlog_hi := Real.log_le_log (by positivity) hhiR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_hi
  have hfac : (3 * 1179648 + 1 : ℝ) = (3 * 1179648 : ℝ) * ((3 * 1179648 + 1 : ℝ) /
      (3 * 1179648 : ℝ)) := by norm_num
  have hsplit_log : Real.log (3 * 1179648 + 1 : ℝ) =
      Real.log 3 + Real.log 1179648 +
        Real.log ((3 * 1179648 + 1 : ℝ) / (3 * 1179648 : ℝ)) := by
    have h3m : (3 * 1179648 : ℝ) = 3 * (1179648 : ℝ) := by norm_num
    conv_lhs => rw [hfac]
    rw [Real.log_mul (by norm_num) (by positivity), h3m,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hsplit_log] at hlog_hi
  have hlt1 : Real.log ((3 * 1179648 + 1 : ℝ) / (3 * 1179648 : ℝ)) <
      ((3 * 1179648 + 1 : ℝ) / (3 * 1179648 : ℝ)) - 1 := by
    refine Real.log_lt_sub_one_of_pos (by positivity) ?_
    norm_num
  have hdiff : ((3 * 1179648 + 1 : ℝ) / (3 * 1179648 : ℝ)) - 1 =
      1 / (3 * 1179648 : ℝ) := by norm_num
  rw [hdiff] at hlt1
  have hmul_lt := mul_lt_mul_of_pos_left hlt1 hK_pos
  have hle_lin : (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤
      (K : ℝ) * Real.log ((3 * 1179648 + 1 : ℝ) / (3 * 1179648 : ℝ)) := by linarith
  have hlt_rhs : (K : ℝ) * (1 / (3 * 1179648 : ℝ)) = (K : ℝ) / (3 * 1179648 : ℝ) := by ring
  rw [hlt_rhs] at hmul_lt
  exact ⟨hpos_lin, lt_of_le_of_lt hle_lin hmul_lt⟩

end CollatzLab

end
