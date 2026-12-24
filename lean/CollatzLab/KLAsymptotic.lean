/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.KrasikovLagarias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic Lower Bound $\pi_1(N) \ge c \cdot N^\alpha$ via Krasikov–Lagarias Certificates

This module lifts the discrete mod-$3^k$ Krasikov–Lagarias difference inequality into the
unconditional polynomial lower bound `(collatzCount N : ℝ) ≥ c * (N : ℝ) ^ α` for `N ≥ 2`.

Main results:
1. `kl_weighted_diff_ineq_real`: real-variable version of `kl_weighted_diff_ineq` on `⌊x⌋₊`.
2. `kl_asymptotic_lower_bound`: finite-window Mellin integral theorem over `[1, N]`.
3. `kl_asymptotic_of_nat_cert`: kernel-friendly integer-certificate bridge avoiding `Finset.filter`.
4. `kl2_pi1_lower_bound`: unconditional lower bound at $k = 2$ ($\alpha = 43 / 100$).
-/

public section

namespace CollatzLab

open MeasureTheory intervalIntegral

/-- Exact count $\pi_1(N)$ of positive integers `1 ≤ n ≤ N` reaching `1` under `collatzT`. -/
@[expose] noncomputable def collatzCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter CollatzReachesOne).card

private lemma nat_floor_div_two {x : ℝ} (hx : 0 ≤ x) : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
    refine Nat.le_floor ?_
    have hfl : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
    push_cast
    linarith
  · refine Nat.le_floor ?_
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hmul : 2 * (⌊x⌋₊ / 2) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ 2
    have hcast : (2 : ℝ) * ((⌊x⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast hmul
    linarith

private lemma odd_preimage_prop_real {k j phi m : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hj : j < 3 ^ (k - 1))
    (hphi : (2 * phi) % 3 ^ k = (3 * j + 1) % 3 ^ k) (hx : 0 ≤ x)
    (hm : m ∈ collatzSet (3 ^ k) phi ⌊3 * x / 2⌋₊) :
    3 * ((2 * m - 1) / 3) + 1 = 2 * m ∧
      (2 * m - 1) / 3 ∈
        collatzOddSet (3 ^ k) j ⌊x⌋₊ ∪
          (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊ ∪
            collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊) := by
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
  have hnx : n ≤ ⌊x⌋₊ := by
    have hm_real : (m : ℝ) ≤ 3 * x / 2 :=
      le_trans (Nat.cast_le.mpr hmx) (Nat.floor_le (by linarith))
    have h3n_real : (3 : ℝ) * (n : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast h3n
    refine Nat.le_floor ?_
    linarith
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
  have hr_div_lt : r / M < 3 := Nat.div_lt_of_lt_mul (by omega)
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

/-- Real-variable odd preimage bound on `⌊3 * x / 2⌋₊` and `⌊x⌋₊`. -/
theorem kl_odd_preimage_bound_real (k j phi : ℕ) (x : ℝ)
    (hk : 1 ≤ k) (hj : j < 3 ^ (k - 1))
    (hphi : (2 * phi) % 3 ^ k = (3 * j + 1) % 3 ^ k) (hx : 0 ≤ x) :
    (collatzSet (3 ^ k) phi ⌊3 * x / 2⌋₊).card ≤
      (collatzOddSet (3 ^ k) j ⌊x⌋₊).card +
      (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊).card +
      (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card := by
  classical
  let s0 := collatzOddSet (3 ^ k) j ⌊x⌋₊
  let s1 := collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊
  let s2 := collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊
  have hle : (collatzSet (3 ^ k) phi ⌊3 * x / 2⌋₊).card ≤ (s0 ∪ (s1 ∪ s2)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / 3) ?_ ?_
    · intro m hm
      exact (odd_preimage_prop_real hk hj hphi hx hm).2
    · intro m₁ hm₁ m₂ hm₂ h_eq
      have h1 := (odd_preimage_prop_real hk hj hphi hx hm₁).1
      have h2 := (odd_preimage_prop_real hk hj hphi hx hm₂).1
      dsimp only at h_eq
      rw [h_eq] at h1
      omega
  calc
    (collatzSet (3 ^ k) phi ⌊3 * x / 2⌋₊).card
        ≤ (s0 ∪ (s1 ∪ s2)).card := hle
    _ ≤ s0.card + (s1 ∪ s2).card := Finset.card_union_le s0 (s1 ∪ s2)
    _ ≤ s0.card + (s1.card + s2.card) :=
        Nat.add_le_add_left (Finset.card_union_le s1 s2) s0.card
    _ = (collatzOddSet (3 ^ k) j ⌊x⌋₊).card +
        (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊).card +
        (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card := by
        simp only [s0, s1, s2, add_assoc]

private lemma pow_three_mod_two' (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma eq_of_two_mul_mod_eq' {mod a b : ℕ} (hodd : mod % 2 = 1)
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

/-- Real-variable weighted Krasikov–Lagarias difference inequality on `⌊x⌋₊`. -/
theorem kl_weighted_diff_ineq_real (k : ℕ) (x : ℝ) (hk : 1 ≤ k) (hx : 0 ≤ x)
    (R J : Finset ℕ) (w t phi : ℕ → ℕ)
    (hR_lt : ∀ r ∈ R, r < 3 ^ k)
    (hR_double : ∀ r ∈ R, (2 * r) % 3 ^ k ∈ R)
    (hJ_lt : ∀ j ∈ J, j < 3 ^ (k - 1))
    (hJ_lift : ∀ j ∈ J, ∀ u < 3, j + u * 3 ^ (k - 1) ∈ R)
    (hphi : ∀ j ∈ J, (2 * phi j) % 3 ^ k = (3 * j + 1) % 3 ^ k)
    (htw : ∀ j ∈ J, ∀ u < 3, t j ≤ w (j + u * 3 ^ (k - 1))) :
    ∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) * ((collatzSet (3 ^ k) r ⌊x / 2⌋₊).card : ℝ) +
      ∑ j ∈ J, (t j : ℝ) * ((collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card : ℝ) ≤
    ∑ r ∈ R, (w r : ℝ) * ((collatzSet (3 ^ k) r ⌊x⌋₊).card : ℝ) := by
  classical
  have hnat :
      ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r ⌊x / 2⌋₊).card +
        ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card ≤
      ∑ r ∈ R, w r * (collatzSet (3 ^ k) r ⌊x⌋₊).card := by
    have hmod_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have hmod_odd : (3 ^ k) % 2 = 1 := pow_three_mod_two' k
    have hpart_sum :
        ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) ((2 * r) % 3 ^ k) ⌊x⌋₊).card =
          ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r ⌊x / 2⌋₊).card +
          ∑ r ∈ R, w ((2 * r) % 3 ^ k) *
            (collatzOddSet (3 ^ k) ((2 * r) % 3 ^ k) ⌊x⌋₊).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r hr
      have hr_lt := hR_lt r hr
      have h2r_lt : (2 * r) % 3 ^ k < 3 ^ k := Nat.mod_lt (2 * r) hmod_pos
      rw [kl_even_odd_partition (3 ^ k) ((2 * r) % 3 ^ k) r ⌊x⌋₊
          hmod_pos hmod_odd h2r_lt hr_lt rfl,
        nat_floor_div_two hx, Nat.mul_add]
    have himg_double : R.image (fun r => (2 * r) % 3 ^ k) = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨r, hr, rfl⟩
        exact hR_double r hr
      · rw [Finset.card_image_of_injOn]
        intro r₁ hr₁ r₂ hr₂ h_eq
        exact eq_of_two_mul_mod_eq' hmod_odd (hR_lt r₁ hr₁) (hR_lt r₂ hr₂) h_eq
    have sum_double_eq :
        ∀ g : ℕ → ℕ, ∑ r ∈ R, g ((2 * r) % 3 ^ k) = ∑ r ∈ R, g r := by
      intro g
      conv_rhs => rw [← himg_double]
      rw [Finset.sum_image]
      intro r₁ hr₁ r₂ hr₂ h_eq
      exact eq_of_two_mul_mod_eq' hmod_odd (hR_lt r₁ hr₁) (hR_lt r₂ hr₂) h_eq
    have hlhs_eq :
        ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) ((2 * r) % 3 ^ k) ⌊x⌋₊).card =
          ∑ r ∈ R, w r * (collatzSet (3 ^ k) r ⌊x⌋₊).card :=
      sum_double_eq (fun r => w r * (collatzSet (3 ^ k) r ⌊x⌋₊).card)
    have hodd_eq :
        ∑ r ∈ R, w ((2 * r) % 3 ^ k) *
            (collatzOddSet (3 ^ k) ((2 * r) % 3 ^ k) ⌊x⌋₊).card =
          ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card :=
      sum_double_eq (fun r => w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card)
    have hpre_j : ∀ j ∈ J,
        t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card ≤
          ∑ u ∈ Finset.range 3,
            w (j + u * 3 ^ (k - 1)) *
              (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) ⌊x⌋₊).card := by
      intro j hj
      have hpre := kl_odd_preimage_bound_real k j (phi j) x hk (hJ_lt j hj) (hphi j hj) hx
      have ht0 : t j ≤ w (j + 0 * 3 ^ (k - 1)) := htw j hj 0 (by decide)
      have ht1 : t j ≤ w (j + 1 * 3 ^ (k - 1)) := htw j hj 1 (by decide)
      have ht2 : t j ≤ w (j + 2 * 3 ^ (k - 1)) := htw j hj 2 (by decide)
      have hmul0 :=
        Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 0 * 3 ^ (k - 1)) ⌊x⌋₊).card ht0
      have hmul1 :=
        Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 1 * 3 ^ (k - 1)) ⌊x⌋₊).card ht1
      have hmul2 :=
        Nat.mul_le_mul_right (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card ht2
      have hsum3 :
          ∑ u ∈ Finset.range 3,
              w (j + u * 3 ^ (k - 1)) *
                (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) ⌊x⌋₊).card =
            w (j + 0 * 3 ^ (k - 1)) *
              (collatzOddSet (3 ^ k) (j + 0 * 3 ^ (k - 1)) ⌊x⌋₊).card +
            w (j + 1 * 3 ^ (k - 1)) *
              (collatzOddSet (3 ^ k) (j + 1 * 3 ^ (k - 1)) ⌊x⌋₊).card +
            w (j + 2 * 3 ^ (k - 1)) *
              (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card := by
        simp [Finset.sum_range_succ, add_assoc]
      rw [hsum3]
      have htm := Nat.mul_le_mul_left (t j) hpre
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hmul0 hmul1 hmul2 ⊢
      calc
        t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card
            ≤ t j * ((collatzOddSet (3 ^ k) j ⌊x⌋₊).card +
                (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊).card +
                (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card) := htm
        _ = t j * (collatzOddSet (3 ^ k) j ⌊x⌋₊).card +
              t j * (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊).card +
              t j * (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card := by ring
        _ ≤ w j * (collatzOddSet (3 ^ k) j ⌊x⌋₊).card +
              w (j + 3 ^ (k - 1)) * (collatzOddSet (3 ^ k) (j + 3 ^ (k - 1)) ⌊x⌋₊).card +
              w (j + 2 * 3 ^ (k - 1)) *
                (collatzOddSet (3 ^ k) (j + 2 * 3 ^ (k - 1)) ⌊x⌋₊).card :=
            Nat.add_le_add (Nat.add_le_add hmul0 hmul1) hmul2
    have hpre_sum :
        ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card ≤
          ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card := by
      calc
        ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card
            ≤ ∑ j ∈ J, ∑ u ∈ Finset.range 3,
                w (j + u * 3 ^ (k - 1)) *
                  (collatzOddSet (3 ^ k) (j + u * 3 ^ (k - 1)) ⌊x⌋₊).card :=
            Finset.sum_le_sum hpre_j
        _ = ∑ p ∈ J ×ˢ Finset.range 3,
              w (p.1 + p.2 * 3 ^ (k - 1)) *
                (collatzOddSet (3 ^ k) (p.1 + p.2 * 3 ^ (k - 1)) ⌊x⌋₊).card := by
            rw [Finset.sum_product]
        _ = ∑ r ∈ (J ×ˢ Finset.range 3).image (fun p => p.1 + p.2 * 3 ^ (k - 1)),
              w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card := by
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
        _ ≤ ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card := by
            apply Finset.sum_le_sum_of_subset
            intro r hr
            rw [Finset.mem_image] at hr
            rcases hr with ⟨⟨j, u⟩, hju, rfl⟩
            simp only [Finset.mem_product, Finset.mem_range] at hju
            exact hJ_lift j hju.1 u hju.2
    calc
      ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r ⌊x / 2⌋₊).card +
          ∑ j ∈ J, t j * (collatzSet (3 ^ k) (phi j) ⌊3 * x / 2⌋₊).card
          ≤ ∑ r ∈ R, w ((2 * r) % 3 ^ k) * (collatzSet (3 ^ k) r ⌊x / 2⌋₊).card +
            ∑ r ∈ R, w r * (collatzOddSet (3 ^ k) r ⌊x⌋₊).card :=
          Nat.add_le_add_left hpre_sum _
      _ = ∑ r ∈ R, w r * (collatzSet (3 ^ k) r ⌊x⌋₊).card := by
          rw [← hodd_eq, ← hpart_sum, hlhs_eq]
  exact_mod_cast hnat

private lemma collatzSet_mono {mod r a b : ℕ} (hab : a ≤ b) :
    (collatzSet mod r a).card ≤ (collatzSet mod r b).card := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 hab⟩, hn.2⟩

private lemma collatzSet_floor_eq_zero_of_lt_one {mod r : ℕ} {u : ℝ} (hu : u < 1) :
    (collatzSet mod r ⌊u⌋₊).card = 0 := by
  have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr hu
  rw [hfl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro n hn
  simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hn
  omega

private lemma collatzSet_phi_floor_eq_zero_of_lt_three_halves {k j phi : ℕ} {u : ℝ}
    (hk : 1 ≤ k) (hphi : (2 * phi) % 3 ^ k = (3 * j + 1) % 3 ^ k) (hu : u < 3 / 2) :
    (collatzSet (3 ^ k) phi ⌊u⌋₊).card = 0 := by
  have hfl : ⌊u⌋₊ ≤ 1 := by
    by_cases hneg : u < 0
    · rw [Nat.floor_of_nonpos hneg.le]
      omega
    · have hu2 : u < (2 : ℕ) := by norm_num at hu ⊢; linarith
      have := Nat.floor_lt (by linarith : 0 ≤ u) |>.mpr hu2
      omega
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro n hn
  simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn1, hnu⟩, hnmod, -⟩
  have hn_eq : n = 1 := by omega
  subst hn_eq
  have hdvd : 3 ∣ 3 ^ k :=
    ⟨3 ^ (k - 1), by conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']⟩
  have h1lt : 1 < 3 ^ k := one_lt_pow₀ (by decide) (by omega)
  have hmod3 : phi % 3 = 1 % 3 := by
    have h1 : (1 : ℕ) % 3 ^ k = 1 := Nat.mod_eq_of_lt h1lt
    rw [h1] at hnmod
    rw [← hnmod]
  have h2phi : ((2 * phi) % 3 ^ k) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd (2 * phi) hdvd, Nat.mul_mod, hmod3]
  have h3j : ((3 * j + 1) % 3 ^ k) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd (3 * j + 1) hdvd]
    omega
  rw [hphi] at h2phi
  omega

private lemma collatzSet_one_pos {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ (collatzSet (3 ^ k) 1 ⌊u⌋₊).card := by
  classical
  have h1_fl : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num; exact hu)
  have h3k : 1 < 3 ^ k := one_lt_pow₀ (by decide) (by omega)
  refine Finset.card_pos.mpr ⟨1, ?_⟩
  simp only [collatzSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, h1_fl⟩, Nat.mod_eq_of_lt h3k, ⟨0, rfl⟩⟩

private lemma sum_collatzSet_le_collatzCount {mod : ℕ} (R : Finset ℕ)
    (_hR : ∀ r ∈ R, r < mod) (N : ℕ) :
    ∑ r ∈ R, (collatzSet mod r N).card ≤ collatzCount N := by
  classical
  have hdisj : (R : Set ℕ).PairwiseDisjoint (fun r => collatzSet mod r N) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    simp only [collatzSet, Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.1.symm.trans hn₂.2.1)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_biUnion] at hn
  rcases hn with ⟨r, _, hnr⟩
  simp only [collatzSet, Finset.mem_filter] at hnr
  simp only [Finset.mem_filter]
  exact ⟨hnr.1, hnr.2.2⟩

private lemma weighted_integral_integrable {mod : ℕ} (r : ℕ) (α a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun u => ((collatzSet mod r ⌊u⌋₊).card : ℝ) * u ^ (-α - 1))
      volume a b := by
  have hmono : MonotoneOn (fun u : ℝ => ((collatzSet mod r ⌊u⌋₊).card : ℝ))
      (Set.uIcc a b) := by
    intro x _ y _ hxy
    exact Nat.cast_le.mpr (collatzSet_mono (Nat.floor_mono hxy))
  have hint :
      IntervalIntegrable (fun u : ℝ => ((collatzSet mod r ⌊u⌋₊).card : ℝ)) volume a b :=
    hmono.intervalIntegrable (μ := volume)
  refine hint.mul_continuousOn ?_
  refine ContinuousOn.rpow_const continuousOn_id ?_
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  left
  exact ne_of_gt (lt_of_lt_of_le ha hu.1)

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum s f hs
    rw [intervalIntegral.integral_add hi hsum, ih hs]

private lemma intervalIntegral_eq_zero_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → f x = 0) :
    ∫ x in a..b, f x = 0 := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := MeasureTheory.ae_iff.mpr (by simp)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · filter_upwards [hne] with x hxb hxmem
    rw [Set.uIoc_of_le hab] at hxmem
    exact h x hxmem.1.le (lt_of_le_of_ne hxmem.2 hxb)

/-- Master Krasikov–Lagarias finite-window asymptotic lower bound theorem. -/
theorem kl_asymptotic_lower_bound (k : ℕ) (hk : 1 ≤ k) (R J : Finset ℕ)
    (w t phi : ℕ → ℕ) (α δ : ℝ) (Wmax : ℕ)
    (hα : 0 < α) (hδ : 0 < δ) (hWmax_pos : 0 < Wmax) (h1R : 1 ∈ R)
    (hR_lt : ∀ r ∈ R, r < 3 ^ k)
    (hR_double : ∀ r ∈ R, (2 * r) % 3 ^ k ∈ R)
    (hJ_lt : ∀ j ∈ J, j < 3 ^ (k - 1))
    (hJ_lift : ∀ j ∈ J, ∀ u < 3, j + u * 3 ^ (k - 1) ∈ R)
    (hphi : ∀ j ∈ J, (2 * phi j) % 3 ^ k = (3 * j + 1) % 3 ^ k)
    (_hphi_mem : ∀ j ∈ J, phi j ∈ R)
    (htw : ∀ j ∈ J, ∀ u < 3, t j ≤ w (j + u * 3 ^ (k - 1)))
    (hWmax : ∀ r ∈ R, w r ≤ Wmax)
    (hdrift : ∀ r ∈ R,
      (w r : ℝ) + δ ≤
        (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
        ∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ))
    (N : ℕ) (hN : 2 ≤ N) :
    (δ / (Wmax : ℝ)) * (N : ℝ) ^ α ≤ (collatzCount N : ℝ) := by
  classical
  let X : ℝ := (N : ℝ)
  have hX2 : (2 : ℝ) ≤ X := by
    change (2 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hXpos : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXh_ge1 : (1 : ℝ) ≤ X / 2 := by linarith
  have hXh_le : X / 2 ≤ X := by linarith
  have h3h_le : (3 / 2 : ℝ) ≤ X := by linarith
  have hX_3X : X ≤ 3 * X / 2 := by linarith
  let A : ℕ → ℝ → ℝ := fun r u => ((collatzSet (3 ^ k) r ⌊u⌋₊).card : ℝ)
  let f : ℕ → ℝ → ℝ := fun r u => A r u * u ^ (-α - 1)
  let J_int : ℕ → ℝ := fun r => ∫ u in (1 : ℝ)..X, f r u
  -- Integrability helpers
  have hf_int : ∀ r a b, 0 < a → a ≤ b → IntervalIntegrable (f r) volume a b := by
    intro r a b ha hab
    exact weighted_integral_integrable r α a b ha hab
  have hdiv2_int : ∀ r, IntervalIntegrable (fun u => A r (u / 2) * u ^ (-α - 1)) volume 1 X := by
    intro r
    have hmono : MonotoneOn (fun u : ℝ => A r (u / 2)) (Set.uIcc 1 X) := by
      intro x _ y _ hxy
      exact Nat.cast_le.mpr (collatzSet_mono (Nat.floor_mono (by linarith)))
    refine (hmono.intervalIntegrable (μ := volume)).mul_continuousOn
      (ContinuousOn.rpow_const continuousOn_id ?_)
    intro u hu
    rw [Set.uIcc_of_le hX1] at hu
    left; linarith [hu.1]
  have hmul32_int :
      ∀ r, IntervalIntegrable (fun u => A r (3 * u / 2) * u ^ (-α - 1)) volume 1 X := by
    intro r
    have hmono : MonotoneOn (fun u : ℝ => A r (3 * u / 2)) (Set.uIcc 1 X) := by
      intro x _ y _ hxy
      exact Nat.cast_le.mpr (collatzSet_mono (Nat.floor_mono (by linarith)))
    refine (hmono.intervalIntegrable (μ := volume)).mul_continuousOn
      (ContinuousOn.rpow_const continuousOn_id ?_)
    intro u hu
    rw [Set.uIcc_of_le hX1] at hu
    left; linarith [hu.1]
  -- Change of variable for u ↦ u / 2
  have h_half_eq : ∀ r : ℕ,
      ∫ u in (1 : ℝ)..X, A r (u / 2) * u ^ (-α - 1) =
        (2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u) := by
    intro r
    have h_ae :
        ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc 1 X →
          A r (u / 2) * u ^ (-α - 1) = (2 : ℝ) ^ (-α - 1) * f r (u / 2) := by
      refine Filter.Eventually.of_forall ?_
      intro u hu
      rw [Set.uIoc_of_le hX1] at hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simp only [f]
      have hpow : u ^ (-α - 1) = (2 : ℝ) ^ (-α - 1) * (u / 2) ^ (-α - 1) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        ring_nf
      rw [hpow]; ring
    rw [intervalIntegral.integral_congr_ae h_ae]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f r) (c := (2 : ℝ)) (by norm_num)]
    have hsplit1 :
        ∫ v in (1 / 2 : ℝ)..(X / 2), f r v =
          (∫ v in (1 / 2 : ℝ)..1, f r v) + ∫ v in (1 : ℝ)..(X / 2), f r v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int r (1 / 2) 1 (by norm_num) (by norm_num))
        (hf_int r 1 (X / 2) (by norm_num) hXh_ge1)).symm
    have hzero : ∫ v in (1 / 2 : ℝ)..1, f r v = 0 := by
      apply intervalIntegral_eq_zero_of_lt (by norm_num)
      intro v _ hv1
      simp only [f, A, collatzSet_floor_eq_zero_of_lt_one hv1, Nat.cast_zero, zero_mul]
    have hsplit2 :
        (∫ v in (1 : ℝ)..(X / 2), f r v) + ∫ v in (X / 2)..X, f r v = J_int r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_int r 1 (X / 2) (by norm_num) hXh_ge1)
        (hf_int r (X / 2) X (by linarith) hXh_le)
    have h2pow : (2 : ℝ) ^ (-α - 1) * (2 : ℝ) = (2 : ℝ) ^ (-α) := by
      calc
        (2 : ℝ) ^ (-α - 1) * (2 : ℝ) = (2 : ℝ) ^ (-α - 1) * (2 : ℝ) ^ (1 : ℝ) := by simp
        _ = (2 : ℝ) ^ ((-α - 1) + 1) := (Real.rpow_add (by norm_num) (-α - 1) 1).symm
        _ = (2 : ℝ) ^ (-α) := by ring_nf
    simp only [smul_eq_mul] at *
    rw [hsplit1, hzero, zero_add]
    have hsub : ∫ v in (1 : ℝ)..(X / 2), f r v = J_int r - ∫ v in (X / 2)..X, f r v := by
      linarith
    rw [hsub]
    calc
      (2 : ℝ) ^ (-α - 1) * (2 * (J_int r - ∫ v in (X / 2)..X, f r v))
          = ((2 : ℝ) ^ (-α - 1) * 2) * (J_int r - ∫ v in (X / 2)..X, f r v) := by ring
      _ = (2 : ℝ) ^ (-α) * (J_int r - ∫ v in (X / 2)..X, f r v) := by rw [h2pow]
  -- Change of variable for u ↦ 3 * u / 2
  have h_three_halves_le : ∀ j ∈ J,
      (3 / 2 : ℝ) ^ α * J_int (phi j) ≤
        ∫ u in (1 : ℝ)..X, A (phi j) (3 * u / 2) * u ^ (-α - 1) := by
    intro j hj
    have h_ae :
        ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc 1 X →
          A (phi j) (3 * u / 2) * u ^ (-α - 1) =
            (3 / 2 : ℝ) ^ (α + 1) * f (phi j) ((3 / 2 : ℝ) * u) := by
      refine Filter.Eventually.of_forall ?_
      intro u hu
      rw [Set.uIoc_of_le hX1] at hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simp only [f]
      have h32u : (3 / 2 : ℝ) * u = 3 * u / 2 := by ring
      rw [h32u]
      have hpow : u ^ (-α - 1) = (3 / 2 : ℝ) ^ (α + 1) * (3 * u / 2) ^ (-α - 1) := by
        have h1 : (3 / 2 : ℝ) ^ (α + 1) = (2 / 3 : ℝ) ^ (-α - 1) := by
          rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          ring_nf
        rw [h1, ← Real.mul_rpow (by norm_num) (by linarith)]
        have h2 : (2 / 3 : ℝ) * (3 * u / 2) = u := by ring
        rw [h2]
      rw [hpow]; ring
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f (phi j)) (c := (3 / 2 : ℝ)) (by norm_num)]
    simp only [smul_eq_mul, mul_one]
    have hmul32 : (3 / 2 : ℝ) * X = 3 * X / 2 := by ring
    rw [hmul32]
    have hpow_c : (3 / 2 : ℝ) ^ (α + 1) * (3 / 2 : ℝ)⁻¹ = (3 / 2 : ℝ) ^ α := by
      calc
        (3 / 2 : ℝ) ^ (α + 1) * (3 / 2 : ℝ)⁻¹
            = (3 / 2 : ℝ) ^ (α + 1) * (3 / 2 : ℝ) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one]
        _ = (3 / 2 : ℝ) ^ ((α + 1) + (-1 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (3 / 2 : ℝ) ^ α := by ring_nf
    rw [← mul_assoc, hpow_c]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    have hsplit_lhs :
        J_int (phi j) =
          (∫ v in (1 : ℝ)..(3 / 2 : ℝ), f (phi j) v) +
            ∫ v in (3 / 2 : ℝ)..X, f (phi j) v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int (phi j) 1 (3 / 2) (by norm_num) (by norm_num))
        (hf_int (phi j) (3 / 2) X (by norm_num) h3h_le)).symm
    have hzero : ∫ v in (1 : ℝ)..(3 / 2 : ℝ), f (phi j) v = 0 := by
      apply intervalIntegral_eq_zero_of_lt (by norm_num)
      intro v _ hv32
      simp only [f, A, collatzSet_phi_floor_eq_zero_of_lt_three_halves hk (hphi j hj) hv32,
        Nat.cast_zero, zero_mul]
    have hsplit_rhs :
        ∫ v in (3 / 2 : ℝ)..(3 * X / 2), f (phi j) v =
          (∫ v in (3 / 2 : ℝ)..X, f (phi j) v) + ∫ v in X..(3 * X / 2), f (phi j) v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int (phi j) (3 / 2) X (by norm_num) h3h_le)
        (hf_int (phi j) X (3 * X / 2) hXpos hX_3X)).symm
    have hnonneg : 0 ≤ ∫ v in X..(3 * X / 2), f (phi j) v := by
      apply intervalIntegral.integral_nonneg hX_3X
      intro v hv
      simp only [f, A]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith [hv.1]) _)
    rw [hsplit_lhs, hzero, zero_add, hsplit_rhs]
    linarith
  -- Pointwise weighted inequality * u^(-α-1) on [1, X]
  let G_lhs : ℝ → ℝ := fun u =>
    ∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) * (A r (u / 2) * u ^ (-α - 1)) +
      ∑ j ∈ J, (t j : ℝ) * (A (phi j) (3 * u / 2) * u ^ (-α - 1))
  let G_rhs : ℝ → ℝ := fun u => ∑ r ∈ R, (w r : ℝ) * f r u
  have hG_le : ∀ u ∈ Set.Icc (1 : ℝ) X, G_lhs u ≤ G_rhs u := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by norm_num) hu.1
    have hpow_nn : 0 ≤ u ^ (-α - 1) := Real.rpow_nonneg hu0 _
    have hineq := kl_weighted_diff_ineq_real k u hk hu0 R J w t phi hR_lt hR_double
      hJ_lt hJ_lift hphi htw
    have hmul := mul_le_mul_of_nonneg_right hineq hpow_nn
    simp only [G_lhs, G_rhs, f, A, add_mul, Finset.sum_mul, mul_assoc] at hmul ⊢
    exact hmul
  have hG_lhs_int : IntervalIntegrable G_lhs volume 1 X := by
    have h1 : IntervalIntegrable
        (fun u => ∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) * (A r (u / 2) * u ^ (-α - 1)))
        volume 1 X :=
      intervalIntegrable_finset_sum R
        (fun r u => (w ((2 * r) % 3 ^ k) : ℝ) * (A r (u / 2) * u ^ (-α - 1)))
        (fun r _ => (hdiv2_int r).const_mul _)
    have h2 : IntervalIntegrable
        (fun u => ∑ j ∈ J, (t j : ℝ) * (A (phi j) (3 * u / 2) * u ^ (-α - 1)))
        volume 1 X :=
      intervalIntegrable_finset_sum J
        (fun j u => (t j : ℝ) * (A (phi j) (3 * u / 2) * u ^ (-α - 1)))
        (fun j _ => (hmul32_int (phi j)).const_mul _)
    exact h1.add h2
  have hG_rhs_int : IntervalIntegrable G_rhs volume 1 X :=
    intervalIntegrable_finset_sum R (fun r u => (w r : ℝ) * f r u)
      (fun r _ => (hf_int r 1 X (by norm_num) hX1).const_mul _)
  have h_int_ineq : ∫ u in (1 : ℝ)..X, G_lhs u ≤ ∫ u in (1 : ℝ)..X, G_rhs u :=
    intervalIntegral.integral_mono_on hX1 hG_lhs_int hG_rhs_int hG_le
  have h_lhs_eval :
      ∫ u in (1 : ℝ)..X, G_lhs u =
        (∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) *
          ((2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u))) +
          ∑ j ∈ J, (t j : ℝ) *
            ∫ u in (1 : ℝ)..X, A (phi j) (3 * u / 2) * u ^ (-α - 1) := by
    have h1 : IntervalIntegrable
        (fun u => ∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) * (A r (u / 2) * u ^ (-α - 1)))
        volume 1 X :=
      intervalIntegrable_finset_sum R
        (fun r u => (w ((2 * r) % 3 ^ k) : ℝ) * (A r (u / 2) * u ^ (-α - 1)))
        (fun r _ => (hdiv2_int r).const_mul _)
    have h2 : IntervalIntegrable
        (fun u => ∑ j ∈ J, (t j : ℝ) * (A (phi j) (3 * u / 2) * u ^ (-α - 1)))
        volume 1 X :=
      intervalIntegrable_finset_sum J
        (fun j u => (t j : ℝ) * (A (phi j) (3 * u / 2) * u ^ (-α - 1)))
        (fun j _ => (hmul32_int (phi j)).const_mul _)
    rw [intervalIntegral.integral_add h1 h2]
    congr 1
    · rw [intervalIntegral_finset_sum R _ (fun r _ => (hdiv2_int r).const_mul _)]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [intervalIntegral.integral_const_mul, h_half_eq r]
    · rw [intervalIntegral_finset_sum J _ (fun j _ => (hmul32_int (phi j)).const_mul _)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [intervalIntegral.integral_const_mul]
  have h_rhs_eval : ∫ u in (1 : ℝ)..X, G_rhs u = ∑ r ∈ R, (w r : ℝ) * J_int r := by
    rw [intervalIntegral_finset_sum R _ (fun r _ => (hf_int r 1 X (by norm_num) hX1).const_mul _)]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [intervalIntegral.integral_const_mul]
  have h_mid_lb :
      ∑ j ∈ J, (3 / 2 : ℝ) ^ α * (t j : ℝ) * J_int (phi j) ≤
        ∑ j ∈ J, (t j : ℝ) *
          ∫ u in (1 : ℝ)..X, A (phi j) (3 * u / 2) * u ^ (-α - 1) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    calc
      (3 / 2 : ℝ) ^ α * (t j : ℝ) * J_int (phi j)
          = (t j : ℝ) * ((3 / 2 : ℝ) ^ α * J_int (phi j)) := by ring
      _ ≤ (t j : ℝ) * ∫ u in (1 : ℝ)..X, A (phi j) (3 * u / 2) * u ^ (-α - 1) :=
          mul_le_mul_of_nonneg_left (h_three_halves_le j hj) (Nat.cast_nonneg _)
  have h_fiber :
      ∑ j ∈ J, (3 / 2 : ℝ) ^ α * (t j : ℝ) * J_int (phi j) =
        ∑ r ∈ R,
          (∑ j ∈ J.filter (fun j => phi j = r),
            (3 / 2 : ℝ) ^ α * (t j : ℝ)) * J_int r := by
    rw [← Finset.sum_fiberwise_of_maps_to _hphi_mem]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [hj.2]
  have h_diff_rearr :
      ∑ r ∈ R,
          ((2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
            (∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
            (w r : ℝ)) * J_int r ≤
        ∑ r ∈ R,
          (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * ∫ u in (X / 2)..X, f r u := by
    have hcomb :
        (∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) *
          ((2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u))) +
          (∑ j ∈ J, (3 / 2 : ℝ) ^ α * (t j : ℝ) * J_int (phi j)) ≤
          ∑ r ∈ R, (w r : ℝ) * J_int r := by
      calc
        (∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) *
            ((2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u))) +
            (∑ j ∈ J, (3 / 2 : ℝ) ^ α * (t j : ℝ) * J_int (phi j))
            ≤ (∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) *
                ((2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u))) +
              ∑ j ∈ J, (t j : ℝ) *
                ∫ u in (1 : ℝ)..X, A (phi j) (3 * u / 2) * u ^ (-α - 1) :=
            add_le_add le_rfl h_mid_lb
        _ = ∫ u in (1 : ℝ)..X, G_lhs u := h_lhs_eval.symm
        _ ≤ ∫ u in (1 : ℝ)..X, G_rhs u := h_int_ineq
        _ = ∑ r ∈ R, (w r : ℝ) * J_int r := h_rhs_eval
    rw [h_fiber] at hcomb
    have h1 :
        ∑ r ∈ R, (w ((2 * r) % 3 ^ k) : ℝ) *
            ((2 : ℝ) ^ (-α) * (J_int r - ∫ u in (X / 2)..X, f r u)) =
          ∑ r ∈ R, (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * J_int r -
            ∑ r ∈ R,
              (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * ∫ u in (X / 2)..X, f r u := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _; ring
    rw [h1] at hcomb
    have h2 :
        ∑ r ∈ R,
            ((2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
              (∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
              (w r : ℝ)) * J_int r =
          ∑ r ∈ R, (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * J_int r +
            ∑ r ∈ R,
              (∑ j ∈ J.filter (fun j => phi j = r),
                (3 / 2 : ℝ) ^ α * (t j : ℝ)) * J_int r -
            ∑ r ∈ R, (w r : ℝ) * J_int r := by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  -- Lower bound LHS
  have hJ_nonneg : ∀ r : ℕ, 0 ≤ J_int r := by
    intro r
    refine intervalIntegral.integral_nonneg hX1 ?_
    intro u hu
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith [hu.1]) _)
  have h_coeff_ge : ∀ r ∈ R,
      δ ≤ (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
        (∑ j ∈ J.filter (fun j => phi j = r),
          (3 / 2 : ℝ) ^ α * (t j : ℝ)) - (w r : ℝ) := by
    intro r hr
    linarith [hdrift r hr]
  have h_lhs_single : δ * J_int 1 ≤
      ∑ r ∈ R,
        ((2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
          (∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
          (w r : ℝ)) * J_int r := by
    calc
      δ * J_int 1 ≤
          ((2 : ℝ) ^ (-α) * (w ((2 * 1) % 3 ^ k) : ℝ) +
            (∑ j ∈ J.filter (fun j => phi j = 1), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
            (w 1 : ℝ)) * J_int 1 := mul_le_mul_of_nonneg_right (h_coeff_ge 1 h1R) (hJ_nonneg 1)
      _ ≤ ∑ r ∈ R,
          ((2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
            (∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
            (w r : ℝ)) * J_int r := by
        refine Finset.single_le_sum (f := fun r =>
          ((2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
            (∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ)) -
            (w r : ℝ)) * J_int r) (fun r hr => ?_) h1R
        exact mul_nonneg (le_trans hδ.le (h_coeff_ge r hr)) (hJ_nonneg r)
  have h_pow_int :
      ∫ u in (1 : ℝ)..X, u ^ (-α - 1) = (1 - X ^ (-α)) / α := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [Set.uIcc_of_le hX1] at h; linarith [h.1]⟩)]
    simp only [Real.one_rpow]
    have hne : α ≠ 0 := ne_of_gt hα
    have hsub : (-α - 1 + 1 : ℝ) = -α := by ring
    rw [hsub]
    field_simp
    ring
  have hJ1_lb : (1 - (2 : ℝ) ^ (-α)) / α ≤ J_int 1 := by
    have hpow_le_J1 : ∫ u in (1 : ℝ)..X, u ^ (-α - 1) ≤ J_int 1 := by
      refine intervalIntegral.integral_mono_on hX1 ?_ (hf_int 1 1 X (by norm_num) hX1) ?_
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id ?_)
        intro u hu
        rw [Set.uIcc_of_le hX1] at hu
        left; linarith [hu.1]
      · intro u hu
        have hu1 : 1 ≤ u := hu.1
        have hc1_nat : 1 ≤ (collatzSet (3 ^ k) 1 ⌊u⌋₊).card := collatzSet_one_pos hk hu1
        have hc1 : (1 : ℝ) ≤ A 1 u := by
          dsimp [A]
          exact_mod_cast hc1_nat
        have hnn : 0 ≤ u ^ (-α - 1) := Real.rpow_nonneg (by linarith) _
        simpa [f] using mul_le_mul_of_nonneg_right hc1 hnn
    have hX_le_2 : X ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hX2 (by linarith)
    have h12 : (1 - (2 : ℝ) ^ (-α)) / α ≤ (1 - X ^ (-α)) / α :=
      div_le_div_of_nonneg_right (by linarith) hα.le
    linarith [h_pow_int]
  -- Upper bound RHS
  have h_tail_int : ∀ r, 0 ≤ ∫ u in (X / 2)..X, f r u := by
    intro r
    refine intervalIntegral.integral_nonneg hXh_le ?_
    intro u hu
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith [hu.1]) _)
  have h_rhs_ub :
      ∑ r ∈ R, (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * ∫ u in (X / 2)..X, f r u ≤
        (2 : ℝ) ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ) *
          ∫ u in (X / 2)..X, u ^ (-α - 1) := by
    have h1 :
        ∑ r ∈ R,
            (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * ∫ u in (X / 2)..X, f r u ≤
          ∑ r ∈ R, (2 : ℝ) ^ (-α) * (Wmax : ℝ) * ∫ u in (X / 2)..X, f r u := by
      refine Finset.sum_le_sum ?_
      intro r hr
      have hw : (w ((2 * r) % 3 ^ k) : ℝ) ≤ Wmax :=
        Nat.cast_le.mpr (hWmax _ (hR_double r hr))
      have hm1 : (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) ≤ (2 : ℝ) ^ (-α) * Wmax :=
        mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (by norm_num) _)
      exact mul_le_mul_of_nonneg_right hm1 (h_tail_int r)
    have h2 :
        ∑ r ∈ R, (2 : ℝ) ^ (-α) * (Wmax : ℝ) * ∫ u in (X / 2)..X, f r u =
          (2 : ℝ) ^ (-α) * (Wmax : ℝ) * ∫ u in (X / 2)..X, ∑ r ∈ R, f r u := by
      rw [← Finset.mul_sum, intervalIntegral_finset_sum R f
        (fun r _ => hf_int r (X / 2) X (by linarith) hXh_le)]
    have h3 :
        ∫ u in (X / 2)..X, ∑ r ∈ R, f r u ≤
          ∫ u in (X / 2)..X, (collatzCount N : ℝ) * u ^ (-α - 1) := by
      refine intervalIntegral.integral_mono_on hXh_le
        (intervalIntegrable_finset_sum R f (fun r _ => hf_int r (X / 2) X (by linarith) hXh_le))
        ?_ ?_
      · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id ?_))
        intro u hu
        rw [Set.uIcc_of_le hXh_le] at hu
        left; linarith [hu.1]
      · intro u hu
        have huX : u ≤ (N : ℝ) := hu.2
        have hflN : ⌊u⌋₊ ≤ N := by
          have := Nat.floor_mono huX
          simpa [X, Nat.floor_natCast] using this
        have hsumA : ∑ r ∈ R, A r u ≤ (collatzCount N : ℝ) := by
          have hs1 : ∑ r ∈ R, (collatzSet (3 ^ k) r ⌊u⌋₊).card ≤
              ∑ r ∈ R, (collatzSet (3 ^ k) r N).card :=
            Finset.sum_le_sum (fun r _ => collatzSet_mono hflN)
          have hs2 := sum_collatzSet_le_collatzCount R hR_lt N
          have hle := le_trans hs1 hs2
          dsimp [A]
          exact_mod_cast hle
        have hnn : 0 ≤ u ^ (-α - 1) := Real.rpow_nonneg (by linarith [hu.1]) _
        simpa [f, Finset.sum_mul] using mul_le_mul_of_nonneg_right hsumA hnn
    rw [intervalIntegral.integral_const_mul] at h3
    have hnn_pre : 0 ≤ (2 : ℝ) ^ (-α) * (Wmax : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    calc
      ∑ r ∈ R, (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) * ∫ u in (X / 2)..X, f r u
          ≤ (2 : ℝ) ^ (-α) * (Wmax : ℝ) * ∫ u in (X / 2)..X, ∑ r ∈ R, f r u :=
          h2 ▸ h1
      _ ≤ (2 : ℝ) ^ (-α) * (Wmax : ℝ) *
            ((collatzCount N : ℝ) * ∫ u in (X / 2)..X, u ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left h3 hnn_pre
      _ = (2 : ℝ) ^ (-α) * (Wmax : ℝ) *
            (collatzCount N : ℝ) * ∫ u in (X / 2)..X, u ^ (-α - 1) := by
          ring
  have h_tail_pow_int :
      (2 : ℝ) ^ (-α) * ∫ u in (X / 2)..X, u ^ (-α - 1) =
        ((1 - (2 : ℝ) ^ (-α)) / α) * X ^ (-α) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [Set.uIcc_of_le hXh_le] at h; linarith [h.1]⟩)]
    have hsub : (-α - 1 + 1 : ℝ) = -α := by ring
    rw [hsub]
    have hXh_pow : (X / 2) ^ (-α) = (2 : ℝ) ^ α * X ^ (-α) := by
      have hdiv : X / 2 = 2⁻¹ * X := by ring
      rw [hdiv, Real.mul_rpow (by norm_num) hXpos.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      ring_nf
    have h2prod : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hne : α ≠ 0 := ne_of_gt hα
    rw [hXh_pow]
    calc
      (2 : ℝ) ^ (-α) * ((X ^ (-α) - (2 : ℝ) ^ α * X ^ (-α)) / -α)
          = (((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α - (2 : ℝ) ^ (-α)) / α) * X ^ (-α) := by
            field_simp; ring
      _ = ((1 - (2 : ℝ) ^ (-α)) / α) * X ^ (-α) := by rw [h2prod]
  have h_const_pos : 0 < (1 - (2 : ℝ) ^ (-α)) / α := by
    have h2lt : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by linarith) hα
  have h_main :
      δ * ((1 - (2 : ℝ) ^ (-α)) / α) ≤
        ((1 - (2 : ℝ) ^ (-α)) / α) * X ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hJ1_lb hδ.le
    have h2 := le_trans h1 (le_trans h_lhs_single (le_trans h_diff_rearr h_rhs_ub))
    calc
      δ * ((1 - (2 : ℝ) ^ (-α)) / α) ≤
          (2 : ℝ) ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ) *
            ∫ u in (X / 2)..X, u ^ (-α - 1) := h2
      _ = ((2 : ℝ) ^ (-α) * ∫ u in (X / 2)..X, u ^ (-α - 1)) *
            (Wmax : ℝ) * (collatzCount N : ℝ) := by ring
      _ = ((1 - (2 : ℝ) ^ (-α)) / α) * X ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ) := by
          rw [h_tail_pow_int]
  have h_cancel : δ ≤ X ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ) := by
    nlinarith [h_const_pos, h_main]
  have hW_pos : (0 : ℝ) < (Wmax : ℝ) := by exact_mod_cast hWmax_pos
  have hX_prod : X ^ (-α) * X ^ α = 1 := by
    rw [← Real.rpow_add hXpos]
    simp
  have hX_alpha_pos : 0 < X ^ α := Real.rpow_pos_of_pos hXpos α
  calc
    (δ / (Wmax : ℝ)) * (N : ℝ) ^ α
        = (δ * X ^ α) / (Wmax : ℝ) := by dsimp [X]; ring
    _ ≤ ((X ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ)) * X ^ α) / (Wmax : ℝ) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_cancel hX_alpha_pos.le)
          hW_pos.le
    _ = (collatzCount N : ℝ) := by
        have h1 : (X ^ (-α) * (Wmax : ℝ) * (collatzCount N : ℝ)) * X ^ α =
            (X ^ (-α) * X ^ α) * (Wmax : ℝ) * (collatzCount N : ℝ) := by ring
        rw [h1, hX_prod, one_mul, mul_comm (Wmax : ℝ),
          mul_div_cancel_right₀ _ (ne_of_gt hW_pos)]
/-- Kernel-friendly integer-certificate bridge avoiding slow `Finset.filter` evaluation. -/
theorem kl_asymptotic_of_nat_cert (k : ℕ) (hk : 1 ≤ k) (R J : Finset ℕ)
    (w t phi : ℕ → ℕ) (phi_inv : ℕ → Option ℕ)
    (p q D p2a p32a δ_num Wmax : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hδ : 0 < δ_num) (hWmax_pos : 0 < Wmax)
    (h1R : 1 ∈ R)
    (hR_lt : ∀ r ∈ R, r < 3 ^ k)
    (hR_double : ∀ r ∈ R, (2 * r) % 3 ^ k ∈ R)
    (hJ_lt : ∀ j ∈ J, j < 3 ^ (k - 1))
    (hJ_lift : ∀ j ∈ J, ∀ u < 3, j + u * 3 ^ (k - 1) ∈ R)
    (hphi : ∀ j ∈ J, (2 * phi j) % 3 ^ k = (3 * j + 1) % 3 ^ k)
    (hphi_mem : ∀ j ∈ J, phi j ∈ R)
    (hphi_inv : ∀ r ∈ R, ∀ j, phi_inv r = some j → j ∈ J ∧ phi j = r)
    (htw : ∀ j ∈ J, ∀ u < 3, t j ≤ w (j + u * 3 ^ (k - 1)))
    (hWmax : ∀ r ∈ R, w r ≤ Wmax)
    (hp2a : p2a ^ q * 2 ^ p ≤ D ^ q)
    (hp32a : p32a ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hdrift_nat : ∀ r ∈ R,
      D * w r + δ_num ≤
        p2a * w ((2 * r) % 3 ^ k) +
          match phi_inv r with | some j => p32a * t j | none => 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ((δ_num : ℝ) / ((D : ℝ) * (Wmax : ℝ))) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (collatzCount N : ℝ) := by
  let α : ℝ := (p : ℝ) / (q : ℝ)
  let δ : ℝ := (δ_num : ℝ) / (D : ℝ)
  have hp_r : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_r : (0 : ℝ) < q := by exact_mod_cast hq
  have hD_r : (0 : ℝ) < D := by exact_mod_cast hD
  have hδ_num_r : (0 : ℝ) < δ_num := by exact_mod_cast hδ
  have hα_pos : 0 < α := div_pos hp_r hq_r
  have hδ_pos : 0 < δ := div_pos hδ_num_r hD_r
  have h_p2a_le : (p2a : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) := by
    rw [← pow_le_pow_iff_left₀ (a := (p2a : ℝ) / (D : ℝ)) (b := (2 : ℝ) ^ (-α))
      (div_nonneg (Nat.cast_nonneg _) hD_r.le) (Real.rpow_nonneg (by norm_num) _) (ne_of_gt hq)]
    have hpow_rhs : ((2 : ℝ) ^ (-α)) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) q, ← Real.rpow_mul (by norm_num)]
      have hmul : -α * (q : ℝ) = -(p : ℝ) := by
        dsimp [α]
        field_simp
      rw [hmul, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hpow_rhs, div_pow, div_le_iff₀ (pow_pos hD_r q)]
    have hcast : ((p2a : ℝ) ^ q * (2 : ℝ) ^ p) ≤ (D : ℝ) ^ q := by exact_mod_cast hp2a
    have h2inv : (0 : ℝ) < ((2 : ℝ) ^ p)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) p)
    calc
      (p2a : ℝ) ^ q = ((p2a : ℝ) ^ q * (2 : ℝ) ^ p) * ((2 : ℝ) ^ p)⁻¹ := by
        field_simp
      _ ≤ (D : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹ := mul_le_mul_of_nonneg_right hcast h2inv.le
      _ = ((2 : ℝ) ^ p)⁻¹ * (D : ℝ) ^ q := by ring
  have h_p32a_le : (p32a : ℝ) / (D : ℝ) ≤ (3 / 2 : ℝ) ^ α := by
    rw [← pow_le_pow_iff_left₀ (a := (p32a : ℝ) / (D : ℝ)) (b := (3 / 2 : ℝ) ^ α)
      (div_nonneg (Nat.cast_nonneg _) hD_r.le) (Real.rpow_nonneg (by norm_num) _) (ne_of_gt hq)]
    have hpow_rhs : ((3 / 2 : ℝ) ^ α) ^ q = (3 : ℝ) ^ p / (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ α) q, ← Real.rpow_mul (by norm_num)]
      have hmul : α * (q : ℝ) = (p : ℝ) := by
        dsimp [α]
        field_simp
      rw [hmul, Real.rpow_natCast, div_pow]
    rw [hpow_rhs, div_pow, div_le_div_iff₀ (pow_pos hD_r q) (pow_pos (by norm_num) p)]
    have hcast : ((p32a : ℝ) ^ q * (2 : ℝ) ^ p) ≤ (D : ℝ) ^ q * (3 : ℝ) ^ p := by
      exact_mod_cast hp32a
    linarith [hcast]
  have hdrift_real : ∀ r ∈ R,
      (w r : ℝ) + δ ≤
        (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) +
        ∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ) := by
    intro r hr
    have hnat : ((D : ℝ) * (w r : ℝ) + (δ_num : ℝ)) ≤
        (p2a : ℝ) * (w ((2 * r) % 3 ^ k) : ℝ) +
          ((match phi_inv r with | some j => p32a * t j | none => 0 : ℕ) : ℝ) := by
      exact_mod_cast hdrift_nat r hr
    have hdiv := div_le_div_of_nonneg_right hnat hD_r.le
    have hterm1 : ((p2a : ℝ) * (w ((2 * r) % 3 ^ k) : ℝ)) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (w ((2 * r) % 3 ^ k) : ℝ) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right h_p2a_le (Nat.cast_nonneg _)
    have hterm2 :
        ((match phi_inv r with | some j => p32a * t j | none => 0 : ℕ) : ℝ) / (D : ℝ) ≤
          ∑ j ∈ J.filter (fun j => phi j = r), (3 / 2 : ℝ) ^ α * (t j : ℝ) := by
      cases hinv : phi_inv r with
      | none =>
        simp only [Nat.cast_zero, zero_div]
        refine Finset.sum_nonneg ?_
        intro j _
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
      | some j =>
        rcases hphi_inv r hr j hinv with ⟨hjJ, hjphi⟩
        have hmem : j ∈ J.filter (fun j' => phi j' = r) := Finset.mem_filter.mpr ⟨hjJ, hjphi⟩
        have hsing :
            ((p32a * t j : ℕ) : ℝ) / (D : ℝ) ≤ (3 / 2 : ℝ) ^ α * (t j : ℝ) := by
          push_cast
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right h_p32a_le (Nat.cast_nonneg _)
        exact le_trans hsing
          (Finset.single_le_sum (f := fun j' => (3 / 2 : ℝ) ^ α * (t j' : ℝ))
            (fun j' _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) hmem)
    have hrew_l : ((D : ℝ) * (w r : ℝ) + (δ_num : ℝ)) / (D : ℝ) = (w r : ℝ) + δ := by
      dsimp [δ]
      field_simp
    have hrew_r :
        ((p2a : ℝ) * (w ((2 * r) % 3 ^ k) : ℝ) +
            ((match phi_inv r with | some j => p32a * t j | none => 0 : ℕ) : ℝ)) / (D : ℝ) =
          ((p2a : ℝ) * (w ((2 * r) % 3 ^ k) : ℝ)) / (D : ℝ) +
            ((match phi_inv r with
              | some j => p32a * t j
              | none => 0 : ℕ) : ℝ) / (D : ℝ) := by
      ring
    linarith [hdiv, hrew_l, hrew_r, hterm1, hterm2]
  have hbound := kl_asymptotic_lower_bound k hk R J w t phi α δ Wmax hα_pos hδ_pos hWmax_pos
    h1R hR_lt hR_double hJ_lt hJ_lift hphi hphi_mem htw hWmax hdrift_real N hN
  have hconst : (δ_num : ℝ) / ((D : ℝ) * (Wmax : ℝ)) = δ / (Wmax : ℝ) := by
    dsimp [δ]
    ring
  rw [hconst]
  exact hbound
/-! ## Unconditional $k = 2$ ($\bmod 9$, $\alpha = 43 / 100$) Lower Bound on $\pi_1(N)$ -/

private def kl2_phiInv (r : ℕ) : Option ℕ :=
  match r with
  | 2 => some 1
  | 8 => some 2
  | _ => none

/-- Unconditional $k = 2$ Krasikov–Lagarias lower bound $\pi_1(N) \ge c \cdot N^{43/100}$. -/
theorem kl2_pi1_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ((227 : ℝ) / (500 * 1000 : ℝ)) * (N : ℝ) ^ ((43 : ℝ) / (100 : ℝ)) ≤
      (collatzCount N : ℝ) := by
  simpa using kl_asymptotic_of_nat_cert 2 (by decide) kl2_R kl2_J kl2_wNat kl2_tNat kl2_phiNat
    kl2_phiInv 43 100 500 371 595 227 1000 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) N hN

end CollatzLab

