/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Krasikov–Lagarias Difference Inequalities and $k = 2$ Rational Certificate

This module formalizes the accelerated Collatz map `collatzT`, the reaching-one
predicate `CollatzReachesOne`, and the exact mod-$3^k$ counting sets `collatzSet`
and `collatzOddSet`.

It proves:
1. `kl_even_odd_partition`: exact even/odd partition for `collatzSet mod r x`.
2. `kl_odd_preimage_bound`: exact mod-$3^k$ odd preimage bound via $n \mapsto (3n+1)/2$.
3. `kl_weighted_diff_ineq`: general weighted difference inequality over `Finset` sums.
4. Kernel-verified rational certificate at $k = 2$ ($\bmod 9$, $\alpha = 43/100$):
   `kl2_t_le_w`, `kl2_power_bounds`, `kl2_drift_strict`, and `kl2_weighted_diff_ineq`.
-/

public section

namespace CollatzLab

/-- The accelerated Collatz map `n ↦ n / 2` (even) or `(3 * n + 1) / 2` (odd). -/
@[expose] def collatzT (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `CollatzReachesOne n` holds if some iterate of `collatzT` starting at `n` equals `1`. -/
@[expose] def CollatzReachesOne (n : ℕ) : Prop :=
  ∃ s : ℕ, collatzT^[s] n = 1

lemma collatzT_two_mul (m : ℕ) : collatzT (2 * m) = m := by
  simp [collatzT]

lemma collatzT_odd {n : ℕ} (hn : n % 2 = 1) : collatzT n = (3 * n + 1) / 2 := by
  simp [collatzT, hn]

/-- If `2 * m` reaches `1` under `collatzT`, then `m` reaches `1`. -/
lemma collatzReachesOne_two_mul {m : ℕ} (hm : CollatzReachesOne (2 * m)) :
    CollatzReachesOne m := by
  rcases hm with ⟨s, hs⟩
  cases s with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hs
    omega
  | succ s' =>
    rw [Function.iterate_succ_apply, collatzT_two_mul] at hs
    exact ⟨s', hs⟩

/-- If `m` reaches `1` under `collatzT`, then `2 * m` reaches `1`. -/
lemma collatzReachesOne_of_two_mul {m : ℕ} (hm : CollatzReachesOne m) :
    CollatzReachesOne (2 * m) := by
  rcases hm with ⟨s, hs⟩
  refine ⟨s + 1, ?_⟩
  rw [Function.iterate_succ_apply, collatzT_two_mul]
  exact hs

/-- If `n` is odd and `(3 * n + 1) / 2` reaches `1`, then `n` reaches `1`. -/
lemma collatzReachesOne_odd_step {n : ℕ} (hn : n % 2 = 1)
    (h : CollatzReachesOne ((3 * n + 1) / 2)) : CollatzReachesOne n := by
  rcases h with ⟨s, hs⟩
  refine ⟨s + 1, ?_⟩
  rw [Function.iterate_succ_apply, collatzT_odd hn]
  exact hs

/-- Elements `n ∈ [1, x]` with `n % mod = r` that reach `1` under `collatzT`. -/
@[expose] noncomputable def collatzSet (mod r x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (fun n => n % mod = r ∧ CollatzReachesOne n)

/-- Odd elements `n ∈ [1, x]` with `n % mod = r` that reach `1` under `collatzT`. -/
@[expose] noncomputable def collatzOddSet (mod r x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (fun n => n % 2 = 1 ∧ n % mod = r ∧ CollatzReachesOne n)

private lemma eq_of_two_mul_mod_eq {mod a b : ℕ} (hodd : mod % 2 = 1)
    (ha : a < mod) (hb : b < mod) (h : (2 * a) % mod = (2 * b) % mod) : a = b := by
  have h1 : (2 * a) % mod = if 2 * a < mod then 2 * a else 2 * a - mod := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 * b) % mod = if 2 * b < mod then 2 * b else 2 * b - mod := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma pow_three_mod_two (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Exact even/odd partition identity for `collatzSet mod r x` when `mod` is odd. -/
theorem kl_even_odd_partition (mod r r_half x : ℕ) (hmod : 0 < mod) (hodd : mod % 2 = 1)
    (_hr : r < mod) (hrhalf : r_half < mod) (hhalf : (2 * r_half) % mod = r) :
    (collatzSet mod r x).card =
      (collatzSet mod r_half (x / 2)).card + (collatzOddSet mod r x).card := by
  classical
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := collatzSet mod r x) (fun n => n % 2 = 0)
  have hodd_eq :
      (collatzSet mod r x).filter (fun n => ¬ n % 2 = 0) = collatzOddSet mod r x := by
    ext n
    simp only [collatzSet, collatzOddSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, hnx⟩, hmodr, hreach⟩, hneven⟩
      exact ⟨⟨h1, hnx⟩, by omega, hmodr, hreach⟩
    · rintro ⟨⟨h1, hnx⟩, hnodd, hmodr, hreach⟩
      exact ⟨⟨⟨h1, hnx⟩, hmodr, hreach⟩, by omega⟩
  have heven_eq :
      ((collatzSet mod r x).filter (fun n => n % 2 = 0)).card =
        (collatzSet mod r_half (x / 2)).card := by
    refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
    · intro n hn
      simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨⟨⟨hn1, hnx⟩, hnmod, hreach⟩, hneven⟩
      have h2m : 2 * (n / 2) = n := by omega
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · apply eq_of_two_mul_mod_eq hodd (Nat.mod_lt (n / 2) hmod) hrhalf
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h2m, hnmod, ← hhalf]
      · rw [← h2m] at hreach
        exact collatzReachesOne_two_mul hreach
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_filter] at hn₁ hn₂
      omega
    · intro m hm
      simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hmx⟩, hmmod, hreach⟩
      refine ⟨2 * m, ?_, by omega⟩
      simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_, collatzReachesOne_of_two_mul hreach⟩, by omega⟩
      rw [Nat.mul_mod, hmmod, ← hhalf, Nat.mul_mod 2 r_half, Nat.mod_eq_of_lt hrhalf]
  rw [← hpart, heven_eq, hodd_eq]

private lemma odd_preimage_prop {k j phi x m : ℕ} (hk : 1 ≤ k) (hj : j < 3 ^ (k - 1))
    (hphi : (2 * phi) % 3 ^ k = (3 * j + 1) % 3 ^ k)
    (hm : m ∈ collatzSet (3 ^ k) phi (3 * x / 2)) :
    3 * ((2 * m - 1) / 3) + 1 = 2 * m ∧
      (2 * m - 1) / 3 ∈
        collatzOddSet (3 ^ k) j x ∪
          (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x ∪
            collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x) := by
  set M := 3 ^ (k - 1)
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hkpow : 3 ^ k = 3 * M := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']
  simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, hmx⟩, hmmod, hreach⟩
  have h2m_mod_pow : (2 * m) % 3 ^ k = (3 * j + 1) % 3 ^ k := by
    have hphi_lt : phi < 3 ^ k := hmmod ▸ Nat.mod_lt m (Nat.pow_pos (by decide))
    rw [Nat.mul_mod, hmmod, ← hphi, Nat.mul_mod 2 phi, Nat.mod_eq_of_lt hphi_lt]
  have h2m_mod3 : (2 * m) % 3 = 1 := by
    have hdvd : 3 ∣ 3 ^ k := ⟨M, hkpow⟩
    calc
      (2 * m) % 3 = ((2 * m) % 3 ^ k) % 3 := (Nat.mod_mod_of_dvd (2 * m) hdvd).symm
      _ = ((3 * j + 1) % 3 ^ k) % 3 := by rw [h2m_mod_pow]
      _ = (3 * j + 1) % 3 := Nat.mod_mod_of_dvd (3 * j + 1) hdvd
      _ = 1 := by omega
  have hm_mod3 : m % 3 = 2 := by omega
  have h3n : 3 * ((2 * m - 1) / 3) + 1 = 2 * m := by omega
  set n := (2 * m - 1) / 3
  refine ⟨h3n, ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnx : n ≤ x := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn_reach : CollatzReachesOne n := by
    apply collatzReachesOne_odd_step hn_odd
    have hdiv : (3 * n + 1) / 2 = m := by omega
    rw [hdiv]
    exact hreach
  have h3n_eq : 3 * n + 1 = 3 ^ k * (n / M) + (3 * (n % M) + 1) := by
    calc
      3 * n + 1 = 3 * (M * (n / M) + n % M) + 1 := by rw [Nat.div_add_mod]
      _ = (3 * M) * (n / M) + (3 * (n % M) + 1) := by ring
      _ = 3 ^ k * (n / M) + (3 * (n % M) + 1) := by rw [hkpow]
  have hn_mod_M : n % M = j := by
    have hlt1 : 3 * (n % M) + 1 < 3 ^ k := by
      have := Nat.mod_lt n hMpos
      omega
    have hlt2 : 3 * j + 1 < 3 ^ k := by omega
    have hmod_eq : 3 * (n % M) + 1 = 3 * j + 1 := by
      calc
        3 * (n % M) + 1 = (3 ^ k * (n / M) + (3 * (n % M) + 1)) % 3 ^ k := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt1]
        _ = (2 * m) % 3 ^ k := by rw [← h3n_eq, h3n]
        _ = (3 * j + 1) % 3 ^ k := h2m_mod_pow
        _ = 3 * j + 1 := Nat.mod_eq_of_lt hlt2
    omega
  set r := n % 3 ^ k
  have hr_lt : r < 3 * M := by
    rw [← hkpow]
    exact Nat.mod_lt n (Nat.pow_pos (by decide))
  have hr_mod_M : r % M = j := by
    have hdvd : M ∣ 3 ^ k := ⟨3, by rw [hkpow, Nat.mul_comm]⟩
    calc
      r % M = n % M := Nat.mod_mod_of_dvd n hdvd
      _ = j := hn_mod_M
  have hr_eq : r = M * (r / M) + j := by
    calc
      r = M * (r / M) + r % M := (Nat.div_add_mod r M).symm
      _ = M * (r / M) + j := by rw [hr_mod_M]
  have hr_div_lt : r / M < 3 := by
    exact Nat.div_lt_of_lt_mul (by omega)
  simp only [Finset.mem_union, collatzOddSet, Finset.mem_filter, Finset.mem_Icc]
  have hr_cases : r = j ∨ r = j + M ∨ r = j + 2 * M := by
    have hdiv : r / M < 3 := hr_div_lt
    generalize r / M = q at hr_eq hdiv
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl | rfl
    · left; rw [hr_eq]; ring
    · right; left; rw [hr_eq]; ring
    · right; right; rw [hr_eq]; ring
  rcases hr_cases with h0 | h1 | h2
  · left; exact ⟨⟨hn1, hnx⟩, hn_odd, h0, hn_reach⟩
  · right; left; exact ⟨⟨hn1, hnx⟩, hn_odd, h1, hn_reach⟩
  · right; right; exact ⟨⟨hn1, hnx⟩, hn_odd, h2, hn_reach⟩

/-- Exact mod-`3 ^ k` odd preimage bound for `collatzSet`. -/
theorem kl_odd_preimage_bound (k j phi x : ℕ) (hk : 1 ≤ k) (hj : j < 3 ^ (k - 1))
    (hphi : (2 * phi) % 3 ^ k = (3 * j + 1) % 3 ^ k) :
    (collatzSet (3 ^ k) phi (3 * x / 2)).card ≤
      (collatzOddSet (3 ^ k) j x).card +
      (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x).card +
      (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card := by
  classical
  let s0 := collatzOddSet (3 ^ k) j x
  let s1 := collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x
  let s2 := collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x
  have hle : (collatzSet (3 ^ k) phi (3 * x / 2)).card ≤ (s0 ∪ (s1 ∪ s2)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / 3) ?_ ?_
    · intro m hm
      exact (odd_preimage_prop hk hj hphi hm).2
    · intro m₁ hm₁ m₂ hm₂ h_eq
      have h1 := (odd_preimage_prop hk hj hphi hm₁).1
      have h2 := (odd_preimage_prop hk hj hphi hm₂).1
      dsimp only at h_eq
      rw [h_eq] at h1
      omega
  calc
    (collatzSet (3 ^ k) phi (3 * x / 2)).card
        ≤ (s0 ∪ (s1 ∪ s2)).card := hle
    _ ≤ s0.card + (s1 ∪ s2).card := Finset.card_union_le s0 (s1 ∪ s2)
    _ ≤ s0.card + (s1.card + s2.card) :=
        Nat.add_le_add_left (Finset.card_union_le s1 s2) s0.card
    _ = (collatzOddSet (3 ^ k) j x).card +
        (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x).card +
        (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card := by
        simp only [s0, s1, s2, add_assoc]

/-- General weighted Krasikov–Lagarias difference inequality at modulus `3 ^ k`. -/
theorem kl_weighted_diff_ineq (k x : ℕ) (hk : 1 ≤ k) (R J : Finset ℕ)
    (w t phi : ℕ → ℕ)
    (hR_lt : ∀ r ∈ R, r < 3 ^ k)
    (hR_double : ∀ r ∈ R, (2 * r) % 3 ^ k ∈ R)
    (hJ_lt : ∀ j ∈ J, j < 3 ^ (k - 1))
    (hJ_lift : ∀ j ∈ J, ∀ u < 3, j + u * 3 ^ (k - 1) ∈ R)
    (hphi : ∀ j ∈ J, (2 * phi j) % 3 ^ k = (3 * j + 1) % 3 ^ k)
    (htw : ∀ j ∈ J, ∀ u < 3, t j ≤ w (j + u * 3 ^ (k - 1))) :
    ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r (x / 2)).card +
      ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card ≤
    ∑ r ∈ R, w r * (collatzSet (3 ^ k) r x).card := by
  classical
  have hmod_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hmod_odd : (3 ^ k) % 2 = 1 := pow_three_mod_two k
  have hpart_sum :
      ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) ((2 * r) % 3 ^ k) x).card =
        ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r (x / 2)).card +
        ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzOddSet (3 ^ k) ((2 * r) % 3 ^ k) x).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hr_lt := hR_lt r hr
    have h2r_lt : (2 * r) % 3 ^ k < 3 ^ k := Nat.mod_lt (2 * r) hmod_pos
    rw [kl_even_odd_partition (3 ^ k) ((2 * r) % 3 ^ k) r x hmod_pos hmod_odd h2r_lt hr_lt rfl,
      Nat.mul_add]
  have himg_double : R.image (fun r => (2 * r) % 3 ^ k) = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact hR_double r hr
    · rw [Finset.card_image_of_injOn]
      intro r₁ hr₁ r₂ hr₂ h_eq
      exact eq_of_two_mul_mod_eq hmod_odd (hR_lt r₁ hr₁) (hR_lt r₂ hr₂) h_eq
  have sum_double_eq :
      ∀ g : ℕ → ℕ, ∑ r ∈ R, g ((2 * r) % 3 ^ k) = ∑ r ∈ R, g r := by
    intro g
    conv_rhs => rw [← himg_double]
    rw [Finset.sum_image]
    intro r₁ hr₁ r₂ hr₂ h_eq
    exact eq_of_two_mul_mod_eq hmod_odd (hR_lt r₁ hr₁) (hR_lt r₂ hr₂) h_eq
  have hlhs_eq :
      ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) ((2 * r) % 3 ^ k) x).card =
        ∑ r ∈ R, w r * (collatzSet (3 ^ k) r x).card :=
    sum_double_eq (fun r => w r * (collatzSet (3 ^ k) r x).card)
  have hodd_eq :
      ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzOddSet (3 ^ k) ((2 * r) % 3 ^ k) x).card =
        ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r x).card :=
    sum_double_eq (fun r => w r * (collatzOddSet (3 ^ k) r x).card)
  have hpre_j : ∀ j ∈ J,
      t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card ≤
        ∑ u ∈ Finset.range 3,
          w (j + u * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) x).card := by
    intro j hj
    have hpre := kl_odd_preimage_bound k j (phi j) x hk (hJ_lt j hj) (hphi j hj)
    have ht0 : t j ≤ w (j + 0 * 3 ^ (k - 1)) := htw j hj 0 (by decide)
    have ht1 : t j ≤ w (j + 1 * 3 ^ (k - 1)) := htw j hj 1 (by decide)
    have ht2 : t j ≤ w (j + 2 * 3 ^ (k - 1)) := htw j hj 2 (by decide)
    have hmul0 := Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 0 * 3 ^ (k - 1)) x).card ht0
    have hmul1 := Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 1 * 3 ^ (k - 1)) x).card ht1
    have hmul2 := Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card ht2
    have hsum3 :
        ∑ u ∈ Finset.range 3,
            w (j + u * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) x).card =
          w (j + 0 * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 0 * 3 ^ (k - 1)) x).card +
          w (j + 1 * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 1 * 3 ^ (k - 1)) x).card +
          w (j + 2 * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [hsum3]
    have htm := Nat.mul_le_mul_left (t j) hpre
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hmul0 hmul1 hmul2 ⊢
    calc
      t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card
          ≤ t j * ((collatzOddSet (3 ^ k) j x).card +
              (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x).card +
              (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card) := htm
      _ = t j * (collatzOddSet (3 ^ k) j x).card +
            t j * (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x).card +
            t j * (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card := by ring
      _ ≤ w j * (collatzOddSet (3 ^ k) j x).card +
            w (j + 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) x).card +
            w (j + 2 * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) x).card :=
          Nat.add_le_add (Nat.add_le_add hmul0 hmul1) hmul2
  have hpre_sum :
      ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card ≤
        ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r x).card := by
    calc
      ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card
          ≤ ∑ j ∈ J, ∑ u ∈ Finset.range 3,
              w (j + u * 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) x).card :=
          Finset.sum_le_sum hpre_j
      _ = ∑ p ∈ J ×ˢ Finset.range 3,
            w (p.1 + p.2 * 3 ^ (k - 1)) *
              (collatzOddSet (3 ^ k) (p.1 + p.2 * 3 ^ (k - 1)) x).card := by
          rw [Finset.sum_product]
      _ = ∑ r ∈ (J ×ˢ Finset.range 3).image (fun p => p.1 + p.2 * 3 ^ (k - 1)),
            w r * (collatzOddSet (3 ^ k) r x).card := by
          rw [Finset.sum_image]
          intro p₁ hp₁ p₂ hp₂ h_eq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          have hMpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
          have hj1 := hJ_lt p₁.1 hp₁.1
          have hj2 := hJ_lt p₂.1 hp₂.1
          have hmod_eq : p₁.1 = p₂.1 := by
            have := congrArg (· % 3 ^ (k - 1)) h_eq
            simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj1,
              Nat.mod_eq_of_lt hj2] using this
          have hdiv_eq : p₁.2 = p₂.2 := by
            have := congrArg (· / 3 ^ (k - 1)) h_eq
            simpa [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hj1,
              Nat.div_eq_of_lt hj2] using this
          ext <;> assumption
      _ ≤ ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r x).card := by
          apply Finset.sum_le_sum_of_subset
          intro r hr
          rw [Finset.mem_image] at hr
          rcases hr with ⟨⟨j, u⟩, hju, rfl⟩
          simp only [Finset.mem_product, Finset.mem_range] at hju
          exact hJ_lift j hju.1 u hju.2
  calc
    ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r (x / 2)).card +
        ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) (3 * x / 2)).card
        ≤ ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r (x / 2)).card +
          ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r x).card :=
        Nat.add_le_add_left hpre_sum _
    _ = ∑ r ∈ R, w r * (collatzSet (3 ^ k) r x).card := by
        rw [← hodd_eq, ← hpart_sum, hlhs_eq]

/-! ## Kernel-Verified Rational $k = 2$ ($\bmod 9$) Certificate ($\alpha = 43 / 100$) -/

/-- Verified weights `w` on residue classes `[1, 2, 4, 5, 7, 8]` mod `9`. -/
@[expose] def kl2_w : Fin 6 → ℕ := ![739, 1000, 702, 546, 403, 948]

/-- Verified bridge weights `t` on residue classes `[1, 2]` mod `3`. -/
@[expose] def kl2_t : Fin 2 → ℕ := ![403, 546]

/-- Residue classes coprime to `3` mod `9`. -/
@[expose] def kl2_res : Fin 6 → ℕ := ![1, 2, 4, 5, 7, 8]

/-- Residue classes coprime to `3` mod `3`. -/
@[expose] def kl2_prevRes : Fin 2 → ℕ := ![1, 2]

/-- Index of `(2 * r) % 9` in `kl2_res` for each `i : Fin 6`. -/
@[expose] def kl2_twoIdx : Fin 6 → Fin 6 := ![1, 2, 5, 0, 3, 4]

/-- Verify `kl2_twoIdx` matches doubling mod `9` in the Lean 4 kernel. -/
theorem kl2_twoIdx_spec : ∀ i : Fin 6, kl2_res (kl2_twoIdx i) = (2 * kl2_res i) % 9 := by
  decide

/-- Verify `t_j ≤ w_{j + 3u}` for all `j : Fin 2` and `u : Fin 3` purely in the kernel. -/
theorem kl2_t_le_w :
    ∀ (j : Fin 2) (u : Fin 3), kl2_t j ≤ kl2_w ⟨j.1 + 2 * u.1, by omega⟩ := by
  decide

/-- Verify `371/500 ≤ (1/2)^(43/100)` and `119/100 ≤ (3/2)^(43/100)` via integer powers. -/
theorem kl2_power_bounds :
    371 ^ 100 * 2 ^ 43 ≤ 500 ^ 100 ∧ 119 ^ 100 * 2 ^ 43 ≤ 100 ^ 100 * 3 ^ 43 := by
  norm_num

/-- Verify strict rational drift inequality for all 6 residue classes mod `9`. -/
theorem kl2_drift_strict :
    ∀ i : Fin 6,
      (kl2_w i : ℚ) <
        (371 / 500 : ℚ) * (kl2_w (kl2_twoIdx i) : ℚ) +
          (if i = 1 then (119 / 100 : ℚ) * (kl2_t 0 : ℚ)
          else if i = 5 then (119 / 100 : ℚ) * (kl2_t 1 : ℚ) else 0) := by
  intro i
  fin_cases i <;> norm_num [kl2_w, kl2_t, kl2_twoIdx]

/-- Residue-indexed weight function on `ℕ` for `k = 2`. -/
@[expose] def kl2_wNat (r : ℕ) : ℕ :=
  match r with
  | 1 => 739
  | 2 => 1000
  | 4 => 702
  | 5 => 546
  | 7 => 403
  | 8 => 948
  | _ => 0

/-- Preimage bridge weight function on `ℕ` for `k = 2`. -/
@[expose] def kl2_tNat (j : ℕ) : ℕ :=
  match j with
  | 1 => 403
  | 2 => 546
  | _ => 0

/-- Odd-preimage target residue mod `9` for `j ∈ {1, 2}`. -/
@[expose] def kl2_phiNat (j : ℕ) : ℕ :=
  match j with
  | 1 => 2
  | 2 => 8
  | _ => 0

/-- Residue classes coprime to `3` mod `9` as a `Finset ℕ`. -/
@[expose] def kl2_R : Finset ℕ := (Finset.range 9).filter (fun r => r % 3 ≠ 0)

/-- Residue classes coprime to `3` mod `3` as a `Finset ℕ`. -/
@[expose] def kl2_J : Finset ℕ := (Finset.range 3).filter (fun j => j % 3 ≠ 0)

/-- Concrete mod-`9` difference inequality instantiated with `kl2_wNat` and `kl2_tNat`. -/
theorem kl2_weighted_diff_ineq (x : ℕ) :
    ∑ r ∈ kl2_R, kl2_wNat ((2 * r) % 9) * (collatzSet 9 r (x / 2)).card +
      ∑ j ∈ kl2_J, kl2_tNat j * (collatzSet 9 (kl2_phiNat j) (3 * x / 2)).card ≤
    ∑ r ∈ kl2_R, kl2_wNat r * (collatzSet 9 r x).card := by
  simpa using kl_weighted_diff_ineq 2 x (by decide) kl2_R kl2_J kl2_wNat kl2_tNat kl2_phiNat
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end CollatzLab

end
