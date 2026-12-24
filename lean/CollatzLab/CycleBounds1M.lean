/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine
public import CollatzLab.Conv1M.Shard7
public import CollatzLab.Conv1M.Shard39
public import CollatzLab.Conv1M.Shard15
public import CollatzLab.Conv1M.Shard47
public import CollatzLab.Conv1M.Shard27
public import CollatzLab.Conv1M.Shard59
public import CollatzLab.Conv1M.Shard31
public import CollatzLab.Conv1M.Shard63
import all CollatzLab.SimonsDeWeger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Upgraded Unconditional Cycle Lower Bounds via Mod-65536 Accelerated Convergence `< 1,179,648`

This module combines the `8` depth-6 kernel reflection shards (`CollatzLab/Conv1M/Shard*`)
with the four low-depth `certifiesDescent 14` certificates to prove `collatzReachesOne_lt_1179648`
(`n < 1179648 = 18 * 65536`), and derives five upgraded unconditional cycle obstructions:
- `eliahou_nontrivial_cycle_ge_3631`: any non-trivial Collatz cycle has `≥ 3631` odd steps and
  `≥ 5755` compressed steps (up from `971 / 1539`).
- `simons_de_weger_mcycle_le_72`: `m ≤ 72` requires `≥ 15601 / 24727`.
- `simons_de_weger_mcycle_le_12`: `m ≤ 12` requires `≥ 79335 / 125743`.
- `simons_de_weger_mcycle_le_4`: `m ≤ 4` requires `≥ 190537 / 301994`.
- `steiner_nontrivial_1circuit_ge_190537`: any non-trivial 1-circuit satisfies `190537 ≤ a` and
  `301994 ≤ a + b` (`4x` past Round 9 and `381x` past Round 6).
-/

public section

namespace CollatzLab

private lemma cert14_d2_1 : certifiesDescent 14 2 1 = true := by decide

private lemma cert14_d4_3 : certifiesDescent 14 4 3 = true := by decide

private lemma cert14_d5_11 : certifiesDescent 14 5 11 = true := by decide

private lemma cert14_d5_23 : certifiesDescent 14 5 23 = true := by decide

private lemma mod64_exhaust (n : ℕ) (hodd : n % 2 = 1) :
    n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 ∨
    n % 64 = 7 ∨ n % 64 = 39 ∨ n % 64 = 15 ∨ n % 64 = 47 ∨
    n % 64 = 27 ∨ n % 64 = 59 ∨ n % 64 = 31 ∨ n % 64 = 63 := by
  omega

private lemma odd_descend_lt_1179648 (n : ℕ) (hn1 : 1 < n) (hodd : n % 2 = 1)
    (hlt : n < 1179648) : ∃ s : ℕ, collatzT^[s] n < n := by
  have hltq : n < 65536 * 18 := by omega
  rcases mod64_exhaust n hodd with
    h | h | h | h | h | h | h | h | h | h | h | h
  · exact exists_collatzT_descent_of_hasDescent hodd
      (hasDescent_of_certifiesDescent cert14_d2_1 (by simpa using h) hn1)
  · exact exists_collatzT_descent_of_hasDescent hodd
      (hasDescent_of_certifiesDescent cert14_d4_3 (by simpa using h) hn1)
  · exact exists_collatzT_descent_of_hasDescent hodd
      (hasDescent_of_certifiesDescent cert14_d5_11 (by simpa using h) hn1)
  · exact exists_collatzT_descent_of_hasDescent hodd
      (hasDescent_of_certifiesDescent cert14_d5_23 (by simpa using h) hn1)
  · exact checkPrunedMod16_sound 29 6 18 10 6 7 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard7_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 39 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard39_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 15 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard15_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 47 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard47_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 27 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard27_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 59 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard59_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 31 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard31_lt_1179648 n hn1 (by simpa using h) hltq
  · exact checkPrunedMod16_sound 29 6 18 10 6 63 (by omega) (by omega) (by norm_num)
      (by norm_num) check_shard63_lt_1179648 n hn1 (by simpa using h) hltq

/-- Every positive integer `n < 1179648 = 18 * 65536` reaches `1` under `collatzT`
(verified inside the Lean 4 kernel via pruned mod-65536 descent + 8 parallel shards). -/
theorem collatzReachesOne_lt_1179648 : ∀ n, 1 ≤ n → n < 1179648 → CollatzReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hlt
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hn2 : 2 ≤ n := by omega
      by_cases hev : n % 2 = 0
      · have hm_lt : n / 2 < n := by omega
        have hm_pos : 1 ≤ n / 2 := by omega
        rcases ih (n / 2) hm_lt hm_pos (by omega) with ⟨s, hs⟩
        refine ⟨s + 1, ?_⟩
        have hstep : collatzT n = n / 2 := by simp [collatzT, hev]
        rwa [Function.iterate_succ_apply, hstep]
      · have hodd : n % 2 = 1 := by omega
        rcases odd_descend_lt_1179648 n hn2 hodd hlt with ⟨t, ht⟩
        have ht_pos : 1 ≤ collatzT^[t] n := collatzT_iter_pos hn1 t
        rcases ih (collatzT^[t] n) ht ht_pos (by omega) with ⟨s, hs⟩
        exact ⟨s + t, by rwa [Function.iterate_add_apply]⟩

private lemma pow_lt_pow_1m {b1 e1 b2 e2 fuel : ℕ}
    (he1 : e1 < 2 ^ fuel) (he2 : e2 < 2 ^ fuel)
    (hcheck : decide (fastPowAux b1 fuel e1 < fastPowAux b2 fuel e2) = true) :
    b1 ^ e1 < b2 ^ e2 := by
  rw [← fastPowAux_eq b1 fuel e1 he1, ← fastPowAux_eq b2 fuel e2 he2]
  exact decide_eq_true_eq.mp hcheck

private lemma mul_pow_le_mul_pow_1m {a1 e1 b1 f1 a2 e2 b2 f2 fuel : ℕ}
    (he1 : e1 < 2 ^ fuel) (hf1 : f1 < 2 ^ fuel)
    (he2 : e2 < 2 ^ fuel) (hf2 : f2 < 2 ^ fuel)
    (hcheck :
      decide (fastPowAux a1 fuel e1 * fastPowAux b1 fuel f1 ≤
        fastPowAux a2 fuel e2 * fastPowAux b2 fuel f2) = true) :
    a1 ^ e1 * b1 ^ f1 ≤ a2 ^ e2 * b2 ^ f2 := by
  rw [← fastPowAux_eq a1 fuel e1 he1, ← fastPowAux_eq b1 fuel f1 hf1,
    ← fastPowAux_eq a2 fuel e2 he2, ← fastPowAux_eq b2 fuel f2 hf2]
  exact decide_eq_true_eq.mp hcheck

private lemma pow_ratio_mono_ge {M m K p q : ℕ} (hmK : m ≤ K)
    (hK : (M + 1) ^ K * 3 ^ q ≤ M ^ K * 2 ^ p) :
    (M + 1) ^ m * 3 ^ q ≤ M ^ m * 2 ^ p := by
  have h1 : ((M + 1) ^ m * 3 ^ q) * (M + 1) ^ (K - m) = (M + 1) ^ K * 3 ^ q := by
    have hsplit : (M + 1) ^ K = (M + 1) ^ m * (M + 1) ^ (K - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmK]
    rw [hsplit]
    ring
  have h2 : M ^ K * 2 ^ p ≤ (M ^ m * 2 ^ p) * (M + 1) ^ (K - m) := by
    have hsplit : M ^ K = M ^ m * M ^ (K - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmK]
    have hmono : M ^ (K - m) ≤ (M + 1) ^ (K - m) := Nat.pow_le_pow_left (by omega) _
    rw [hsplit]
    calc
      M ^ m * M ^ (K - m) * 2 ^ p = (M ^ m * 2 ^ p) * M ^ (K - m) := by ring
      _ ≤ (M ^ m * 2 ^ p) * (M + 1) ^ (K - m) := Nat.mul_le_mul_left _ hmono
  have hpos : 0 < (M + 1) ^ (K - m) := by positivity
  exact Nat.le_of_mul_le_mul_right (le_trans (le_trans h1.le hK) h2) hpos

private lemma reaches_next_1m {m : ℕ} {x r s : Fin m → ℕ} (hc : IsMCycle m x r s)
    (i : Fin m) : ∀ d : ℕ,
      ∃ t : ℕ, (d = 0 ∨ 1 ≤ t) ∧
        collatzT^[t] (x i) = x ⟨(i.val + d) % m, Nat.mod_lt _ hc.hm⟩ := by
  intro d
  induction d with
  | zero =>
    refine ⟨0, Or.inl rfl, ?_⟩
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    rcases ih with ⟨t, _, ht⟩
    let j : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ hc.hm⟩
    refine ⟨(s j + r j) + t, Or.inr ?_, ?_⟩
    · have hj : 1 ≤ r j := hc.hr j
      omega
    · rw [Function.iterate_add_apply, ht, Function.iterate_add_apply, hc.transition j]
      congr 1
      ext
      simp only [j, Nat.mod_add_mod, add_assoc]

private lemma collatzT_iter_one_mem_1m (k : ℕ) : collatzT^[k] 1 = 1 ∨ collatzT^[k] 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h]; decide
    · left; rw [h]; decide

private lemma reachesOne_periodic_mem_one_two_1m {z P : ℕ} (hP : 1 ≤ P)
    (hcyc : collatzT^[P] z = z) (hr : CollatzReachesOne z) :
    z = 1 ∨ z = 2 := by
  rcases hr with ⟨u, hu⟩
  have hmul : ∀ c : ℕ, collatzT^[c * P] z = z := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hcyc]
  have hge : u ≤ (u + 1) * P := by nlinarith
  have hiter := hmul (u + 1)
  have hsplit : (u + 1) * P = ((u + 1) * P - u) + u := by omega
  rw [hsplit, Function.iterate_add_apply, hu] at hiter
  rw [← hiter]
  exact collatzT_iter_one_mem_1m _

private lemma mcycle_min_ge_1179648 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∀ i : Fin m, 1179648 ≤ x i := by
  intro i
  by_contra hlt
  have hxi_lt : x i < 1179648 := Nat.lt_of_not_le hlt
  have hri : CollatzReachesOne (x i) := collatzReachesOne_lt_1179648 (x i) (hc.hx i) hxi_lt
  rcases reaches_next_1m hc i m with ⟨P, hP_pos, hP⟩
  have hP1 : 1 ≤ P := by
    rcases hP_pos with h0 | h1
    · have := hc.hm; omega
    · exact h1
  have hmodP : (i.val + m) % m = i.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hcyc : collatzT^[P] (x i) = x i := by
    rw [hP]; congr 1; ext; exact hmodP
  have hx_12 : x i = 1 ∨ x i = 2 := reachesOne_periodic_mem_one_two_1m hP1 hcyc hri
  rcases reaches_next_1m hc i (m - i.val) with ⟨t0, _, ht0⟩
  have hmod0 : (i.val + (m - i.val)) % m = 0 := by
    have : i.val + (m - i.val) = m := by omega
    rw [this, Nat.mod_self]
  have hreach0 : collatzT^[t0] (x i) = x ⟨0, hc.hm⟩ := by
    rw [ht0]; congr 1; ext; exact hmod0
  have hx0_12 : x ⟨0, hc.hm⟩ = 1 ∨ x ⟨0, hc.hm⟩ = 2 := by
    rw [← hreach0]
    rcases hx_12 with h1 | h2
    · rw [h1]; exact collatzT_iter_one_mem_1m t0
    · have h21 : collatzT^[1] 1 = 2 := by decide
      rw [h2, ← h21, ← Function.iterate_add_apply]
      exact collatzT_iter_one_mem_1m (t0 + 1)
  apply hnt
  rcases hx0_12 with h1 | h2
  · exact ⟨0, by simp [h1]⟩
  · exact ⟨1, by rw [h2]; decide⟩

/-- Unconditional Eliahou (1993) theorem upgraded via `M = 1179648`: any non-trivial Collatz
cycle has at least `3631` odd steps and `5755` compressed steps (`3.74x` past Round 9). -/
theorem eliahou_nontrivial_cycle_ge_3631 {x N : ℕ} (hc : IsCollatzCycle x N)
    (hnt : ¬ CollatzReachesOne x) :
    3631 ≤ oddStepCount N x ∧ 5755 ≤ N := by
  have hm : ∀ j < N, 1179648 ≤ collatzT^[j] x :=
    nontrivial_cycle_min_ge hc hnt collatzReachesOne_lt_1179648
  have h_lo : 2 ^ 1054 < 3 ^ 665 :=
    pow_lt_pow_1m (fuel := 12) (by decide) (by decide) (by rfl)
  have h_farey : 4701 * 665 = 1054 * 2966 + 1 := by norm_num
  have h_m : (3 * 1179648 + 1) ^ 2966 < 2 ^ 4701 * 1179648 ^ 2966 := by
    have h8 : 3 * 1179648 + 1 = 3538945 := by norm_num
    rw [h8]
    have hmle := mul_pow_le_mul_pow_1m
      (a1 := 3538945) (e1 := 2966) (b1 := 3538945) (f1 := 0)
      (a2 := 2) (e2 := 4701) (b2 := 1179648) (f2 := 2966) (fuel := 13)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
    have hodd : (3538945 ^ 2966) % 2 = 1 := by
      have hpow_odd : ∀ y e : ℕ, y % 2 = 1 → (y ^ e) % 2 = 1 := by
        intro y e hy
        induction e with
        | zero => simp
        | succ e ihe => rw [pow_succ, Nat.mul_mod, ihe, hy]
      exact hpow_odd 3538945 2966 (by norm_num)
    have heven : (2 ^ 4701 * 1179648 ^ 2966) % 2 = 0 := by
      have hd : 2 ∣ 2 ^ 4701 := dvd_pow_self 2 (by omega)
      rcases hd with ⟨q, hq⟩
      rw [hq, mul_assoc]
      omega
    simp only [pow_zero, mul_one] at hmle
    omega
  exact eliahou_farey_lower_bound hc (by omega) hm (by omega) h_lo h_farey h_m

/-- Unconditional Simons-de Weger bound for `m ≤ 72` via `M = 1179648`: any non-trivial
`m`-cycle with `1 ≤ m ≤ 72` has `≥ 15601` odd steps and `≥ 24727` compressed steps. -/
theorem simons_de_weger_mcycle_le_72 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm72 : m ≤ 72) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    15601 ≤ mCycleOddSteps r ∧ 24727 ≤ mCycleLen r s := by
  have hmin := mcycle_min_ge_1179648 hc hnt
  have h_lo : 2 ^ 1054 < 3 ^ 665 :=
    pow_lt_pow_1m (fuel := 12) (by decide) (by decide) (by rfl)
  have h_farey : 23673 * 665 = 1054 * 14936 + 1 := by norm_num
  have hK72 : (1179648 + 1) ^ 72 * 3 ^ 14936 ≤ 1179648 ^ 72 * 2 ^ 23673 :=
    mul_pow_le_mul_pow_1m (a1 := 1179648 + 1) (fuel := 15)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have h_hi : (1179648 + 1) ^ m * 3 ^ 14936 ≤ 1179648 ^ m * 2 ^ 23673 :=
    pow_ratio_mono_ge hm72 hK72
  exact simons_de_weger_farey_bound hc (by omega) hmin (by omega) (by omega) h_lo h_farey h_hi

/-- Unconditional Simons-de Weger bound for `m ≤ 12` via `M = 1179648`: any non-trivial
`m`-cycle with `1 ≤ m ≤ 12` has `≥ 79335` odd steps and `≥ 125743` compressed steps. -/
theorem simons_de_weger_mcycle_le_12 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm12 : m ≤ 12) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    79335 ≤ mCycleOddSteps r ∧ 125743 ≤ mCycleLen r s := by
  have hmin := mcycle_min_ge_1179648 hc hnt
  have h_lo : 2 ^ 50508 < 3 ^ 31867 :=
    pow_lt_pow_1m (fuel := 16) (by decide) (by decide) (by rfl)
  have h_farey : 75235 * 31867 = 50508 * 47468 + 1 := by norm_num
  have hK12 : (1179648 + 1) ^ 12 * 3 ^ 47468 ≤ 1179648 ^ 12 * 2 ^ 75235 :=
    mul_pow_le_mul_pow_1m (a1 := 1179648 + 1) (fuel := 17)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have h_hi : (1179648 + 1) ^ m * 3 ^ 47468 ≤ 1179648 ^ m * 2 ^ 75235 :=
    pow_ratio_mono_ge hm12 hK12
  exact simons_de_weger_farey_bound hc (by omega) hmin (by omega) (by omega) h_lo h_farey h_hi

/-- Unconditional Simons-de Weger bound for `m ≤ 4` via `M = 1179648`: any non-trivial
`m`-cycle with `1 ≤ m ≤ 4` has `≥ 190537` odd steps and `≥ 301994` compressed steps. -/
theorem simons_de_weger_mcycle_le_4 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm4 : m ≤ 4) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    190537 ≤ mCycleOddSteps r ∧ 301994 ≤ mCycleLen r s := by
  have hmin := mcycle_min_ge_1179648 hc hnt
  have h_lo : 2 ^ 176251 < 3 ^ 111202 :=
    pow_lt_pow_1m (fuel := 18) (by decide) (by decide) (by rfl)
  have h_farey : 125743 * 111202 = 176251 * 79335 + 1 := by norm_num
  have hK4 : (1179648 + 1) ^ 4 * 3 ^ 79335 ≤ 1179648 ^ 4 * 2 ^ 125743 :=
    mul_pow_le_mul_pow_1m (a1 := 1179648 + 1) (fuel := 17)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have h_hi : (1179648 + 1) ^ m * 3 ^ 79335 ≤ 1179648 ^ m * 2 ^ 125743 :=
    pow_ratio_mono_ge hm4 hK4
  exact simons_de_weger_farey_bound hc (by omega) hmin (by omega) (by omega) h_lo h_farey h_hi

private lemma isMCycleOfOneCircuit_1m {x a b : ℕ} (hc : IsOneCircuit x a b) :
    IsMCycle 1 (fun _ => x) (fun _ => a) (fun _ => b) where
  hm := le_refl 1
  hx _ := hc.hx
  hr _ := hc.ha
  hs _ := hc.hb
  odd_steps _ := hc.odd_steps
  even_steps _ := hc.even_steps
  transition _ := hc.period

private lemma steiner_not_reachesOne_1m {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) : ¬ CollatzReachesOne x := by
  intro hr
  have hP : 1 ≤ b + a := by
    have := hc.ha
    have := hc.hb
    omega
  have hcyc : collatzT^[b + a] x = x := by
    rw [Function.iterate_add_apply, hc.period]
  have hx12 : x = 1 ∨ x = 2 := reachesOne_periodic_mem_one_two_1m hP hcyc hr
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.ha
  have hx1 : x = 1 := by omega
  have hab : a = 1 ∧ b = 1 := (steiner_trivial_iff hc).mp hx1
  rcases hnt with hx_ne | ha_ne
  · exact hx_ne hx1
  · exact ha_ne hab.1

/-- Unconditional Steiner (1977) + Simons-de Weger 1-circuit lower bound: any non-trivial
1-circuit `(x, a, b)` must satisfy `190537 ≤ a` and `301994 ≤ a + b` (`4x` past Round 9). -/
theorem steiner_nontrivial_1circuit_ge_190537 {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) :
    190537 ≤ a ∧ 301994 ≤ a + b := by
  have hm := isMCycleOfOneCircuit_1m hc
  have hnr : ¬ CollatzReachesOne x := steiner_not_reachesOne_1m hc hnt
  have hres := simons_de_weger_mcycle_le_4 hm (by omega) hnr
  simpa [mCycleOddSteps, mCycleLen] using hres

end CollatzLab

end
