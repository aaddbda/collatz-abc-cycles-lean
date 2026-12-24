/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

/-!
# Syracuse Map and Local 3-Step Contraction Lemmas

This module defines the 2-adic valuation `v2`, the Syracuse map `syracuse`,
and its iteration `syracuseIter`, together with core properties and three
local 3-step contraction theorems covering 50% of all odd integers.
-/

public section

namespace CollatzLab

/-- The 2-adic valuation of a natural number `m`. -/
def v2 (m : ℕ) : ℕ := m.factorization 2

/-- The Syracuse map `n ↦ (3 * n + 1) / 2 ^ v2 (3 * n + 1)`. -/
def syracuse (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ v2 (3 * n + 1)

/-- `k`-fold iteration of the Syracuse map. -/
def syracuseIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syracuseIter k (syracuse n)

lemma v2_dvd_succ (n : ℕ) : 2 ^ v2 (3 * n + 1) ∣ 3 * n + 1 :=
  Nat.ordProj_dvd (3 * n + 1) 2

lemma mul_syracuse_eq (n : ℕ) : 2 ^ v2 (3 * n + 1) * syracuse n = 3 * n + 1 :=
  Nat.mul_div_cancel' (v2_dvd_succ n)

/-- The output of `syracuse` is always odd. -/
lemma syracuse_odd (n : ℕ) : syracuse n % 2 = 1 := by
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hndvd : ¬ 2 ∣ syracuse n := by
    simpa [syracuse, v2] using Nat.not_dvd_ordCompl Nat.prime_two hne
  omega

/-- If `3 * n + 1 = 2 ^ a * q` with `q` odd, then `syracuse n = q`. -/
lemma syracuse_eq_of_odd {n a q : ℕ} (h : 3 * n + 1 = 2 ^ a * q)
    (hq : q % 2 = 1) : syracuse n = q := by
  have hqne : q ≠ 0 := by omega
  have hpow : (2 ^ a).factorization 2 = a := by
    rw [Nat.factorization_pow, Nat.prime_two.factorization]
    simp
  have hqfac : q.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  have hv2 : v2 (3 * n + 1) = a := by
    rw [v2, h, Nat.factorization_mul (by positivity) hqne]
    simp only [Finsupp.coe_add, Pi.add_apply, hpow, hqfac, add_zero]
  rw [syracuse, hv2, h]
  exact Nat.mul_div_cancel_left q (by positivity)

/-- Any power of 2 dividing `3 * n + 1` satisfies `2 ^ a * syracuse n ≤ 3 * n + 1`. -/
lemma syracuse_le_of_dvd {n a : ℕ} (h : 2 ^ a ∣ 3 * n + 1) :
    2 ^ a * syracuse n ≤ 3 * n + 1 := by
  have hne : 3 * n + 1 ≠ 0 := by omega
  have ha : a ≤ v2 (3 * n + 1) :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h
  have hpow : 2 ^ a ≤ 2 ^ v2 (3 * n + 1) := Nat.pow_le_pow_right (by norm_num) ha
  calc
    2 ^ a * syracuse n ≤ 2 ^ v2 (3 * n + 1) * syracuse n :=
      Nat.mul_le_mul_right (syracuse n) hpow
    _ = 3 * n + 1 := mul_syracuse_eq n

/-- For any odd `n`, `2 * syracuse n ≤ 3 * n + 1`. -/
lemma two_mul_syracuse_le {n : ℕ} (hn : n % 2 = 1) :
    2 * syracuse n ≤ 3 * n + 1 := by
  have hdvd : 2 ^ 1 ∣ 3 * n + 1 := by omega
  simpa using syracuse_le_of_dvd hdvd

/-- Local 3-step contraction for `n ≡ 5 (mod 8)`. -/
theorem syracuseIter3_lt_of_mod8_eq5 (n : ℕ) (h : n % 8 = 5) :
    syracuseIter 3 n < n := by
  change syracuse (syracuse (syracuse n)) < n
  by_cases hn : n = 5
  · subst hn
    have h1 : syracuse 5 = 1 :=
      syracuse_eq_of_odd (a := 4) (q := 1) (by norm_num) (by norm_num)
    have h2 : syracuse 1 = 1 :=
      syracuse_eq_of_odd (a := 2) (q := 1) (by norm_num) (by norm_num)
    rw [h1, h2, h2]
    norm_num
  · have h1 : 2 ^ 3 ∣ 3 * n + 1 := by omega
    have hs1 : 8 * syracuse n ≤ 3 * n + 1 := by
      simpa using syracuse_le_of_dvd h1
    have hs2 : 2 * syracuse (syracuse n) ≤ 3 * syracuse n + 1 :=
      two_mul_syracuse_le (syracuse_odd n)
    have hs3 : 2 * syracuse (syracuse (syracuse n)) ≤
        3 * syracuse (syracuse n) + 1 :=
      two_mul_syracuse_le (syracuse_odd (syracuse n))
    omega

/-- Local 3-step contraction for `n ≡ 1 (mod 16)` with `1 < n`. -/
theorem syracuseIter3_lt_of_mod16_eq1 (n : ℕ) (h : n % 16 = 1) (hn : 1 < n) :
    syracuseIter 3 n < n := by
  change syracuse (syracuse (syracuse n)) < n
  have hs1 : syracuse n = (3 * n + 1) / 4 :=
    syracuse_eq_of_odd (a := 2) (q := (3 * n + 1) / 4) (by omega) (by omega)
  have h2 : 2 ^ 2 ∣ 3 * syracuse n + 1 := by omega
  have hs2 : 4 * syracuse (syracuse n) ≤ 3 * syracuse n + 1 := by
    simpa using syracuse_le_of_dvd h2
  have hs3 : 2 * syracuse (syracuse (syracuse n)) ≤
      3 * syracuse (syracuse n) + 1 :=
    two_mul_syracuse_le (syracuse_odd (syracuse n))
  omega

/-- Local 3-step contraction for `n ≡ 3 (mod 16)`. -/
theorem syracuseIter3_lt_of_mod16_eq3 (n : ℕ) (h : n % 16 = 3) :
    syracuseIter 3 n < n := by
  change syracuse (syracuse (syracuse n)) < n
  by_cases hn : n = 3
  · subst hn
    have h1 : syracuse 3 = 5 :=
      syracuse_eq_of_odd (a := 1) (q := 5) (by norm_num) (by norm_num)
    have h2 : syracuse 5 = 1 :=
      syracuse_eq_of_odd (a := 4) (q := 1) (by norm_num) (by norm_num)
    have h3 : syracuse 1 = 1 :=
      syracuse_eq_of_odd (a := 2) (q := 1) (by norm_num) (by norm_num)
    rw [h1, h2, h3]
    norm_num
  · have hs1 : syracuse n = (3 * n + 1) / 2 :=
      syracuse_eq_of_odd (a := 1) (q := (3 * n + 1) / 2) (by omega) (by omega)
    have h2 : 2 ^ 3 ∣ 3 * syracuse n + 1 := by omega
    have hs2 : 8 * syracuse (syracuse n) ≤ 3 * syracuse n + 1 := by
      simpa using syracuse_le_of_dvd h2
    have hs3 : 2 * syracuse (syracuse (syracuse n)) ≤
        3 * syracuse (syracuse n) + 1 :=
      two_mul_syracuse_le (syracuse_odd (syracuse n))
    omega

end CollatzLab

end
