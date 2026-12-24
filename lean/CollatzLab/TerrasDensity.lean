/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.KrasikovLagarias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Terras (1976) Finite Stopping Time Natural Density = 1 Theorem

This module formalizes Terras's parity-vector bijection on `Z / 2^k Z`, derives the exact
`k`-step affine upper bound along compressed Collatz orbits (`collatzT`), establishes an
explicit rational-base binomial Chernoff bound on bad residue classes in blocks of size `2^(8*m)`,
and proves that the natural density of positive integers with finite Collatz stopping time
equals `1` (`terras_natural_density_one`).
-/

public section

namespace CollatzLab

/-- Length-`k` parity bitmask along compressed Collatz iteration `collatzT` starting at `n`. -/
@[expose] def parityBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (n % 2) + 2 * parityBits k (collatzT n)

/-- Hamming weight (number of `1`-bits) of the lowest `k` binary digits of `v`. -/
@[expose] def bitPopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => (v % 2) + bitPopcount k (v / 2)

/-- Number of odd compressed steps taken among the first `k` steps starting from `n`. -/
@[expose] def oddStepCount (k n : ℕ) : ℕ :=
  bitPopcount k (parityBits k n)

theorem parityBits_lt (k n : ℕ) : parityBits k n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [parityBits]
  | succ k ih =>
    simp only [parityBits, pow_succ']
    have hlt := ih (collatzT n)
    omega

theorem bitPopcount_le (k v : ℕ) : bitPopcount k v ≤ k := by
  induction k generalizing v with
  | zero => simp [bitPopcount]
  | succ k ih =>
    simp only [bitPopcount]
    have hle := ih (v / 2)
    omega

theorem oddStepCount_succ (k n : ℕ) :
    oddStepCount (k + 1) n = (n % 2) + oddStepCount k (collatzT n) := by
  simp only [oddStepCount, parityBits, bitPopcount]
  have hmod : ((n % 2) + 2 * parityBits k (collatzT n)) % 2 = n % 2 := by omega
  have hdiv : ((n % 2) + 2 * parityBits k (collatzT n)) / 2 = parityBits k (collatzT n) := by
    omega
  rw [hmod, hdiv]

private lemma modEq_div_two {k x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0)
    (h : x ≡ y [MOD 2 ^ (k + 1)]) : x / 2 ≡ y / 2 [MOD 2 ^ k] := by
  change (x / 2) % 2 ^ k = (y / 2) % 2 ^ k
  change x % 2 ^ (k + 1) = y % 2 ^ (k + 1) at h
  have hmod : x % (2 * 2 ^ k) = y % (2 * 2 ^ k) := by
    simpa [pow_succ'] using h
  have hx2 : x = 2 * (x / 2) := by omega
  have hy2 : y = 2 * (y / 2) := by omega
  rw [hx2, hy2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
  omega

/-- Congruence preservation under compressed Collatz `collatzT`: mod `2^(k+1)` determines
the next iterate mod `2^k`. -/
theorem collatzT_modEq {k a b : ℕ} (h : a ≡ b [MOD 2 ^ (k + 1)]) :
    collatzT a ≡ collatzT b [MOD 2 ^ k] := by
  have h2dvd : 2 ∣ 2 ^ (k + 1) := by
    rw [pow_succ']
    exact dvd_mul_right 2 (2 ^ k)
  have hmod2 : a % 2 = b % 2 := h.of_dvd h2dvd
  by_cases ha : a % 2 = 0
  · have hb : b % 2 = 0 := by omega
    have hca : collatzT a = a / 2 := by
      have ha2 : a = 2 * (a / 2) := by omega
      conv_lhs => rw [ha2]
      rw [collatzT_two_mul]
    have hcb : collatzT b = b / 2 := by
      have hb2 : b = 2 * (b / 2) := by omega
      conv_lhs => rw [hb2]
      rw [collatzT_two_mul]
    rw [hca, hcb]
    exact modEq_div_two ha hb h
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [collatzT_odd ha1, collatzT_odd hb1]
    exact modEq_div_two (by omega) (by omega) ((h.mul_left 3).add_right 1)

/-- `parityBits k n` depends only on `n mod 2^k`. -/
theorem parityBits_modEq {k a b : ℕ} (h : a ≡ b [MOD 2 ^ k]) :
    parityBits k a = parityBits k b := by
  induction k generalizing a b with
  | zero => simp [parityBits]
  | succ k ih =>
    simp only [parityBits]
    have h2dvd : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ']
      exact dvd_mul_right 2 (2 ^ k)
    have hmod2 : a % 2 = b % 2 := h.of_dvd h2dvd
    rw [hmod2, ih (collatzT_modEq h)]

/-- Injectivity of `parityBits k` modulo `2^k`: equal `k`-bit parity vectors determine
a unique congruence class modulo `2^k`. -/
theorem parityBits_inj_mod {k a b : ℕ} (h : parityBits k a = parityBits k b) :
    a ≡ b [MOD 2 ^ k] := by
  induction k generalizing a b with
  | zero => exact Nat.modEq_one
  | succ k ih =>
    simp only [parityBits] at h
    have hmod2 : a % 2 = b % 2 := by omega
    have hrec : parityBits k (collatzT a) = parityBits k (collatzT b) := by omega
    have hc : collatzT a ≡ collatzT b [MOD 2 ^ k] := ih hrec
    have hmul : 2 * collatzT a ≡ 2 * collatzT b [MOD 2 ^ (k + 1)] := by
      change (2 * collatzT a) % 2 ^ (k + 1) = (2 * collatzT b) % 2 ^ (k + 1)
      rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (2 * ·) hc
    by_cases ha : a % 2 = 0
    · have hb : b % 2 = 0 := by omega
      have hca : 2 * collatzT a = a := by
        have ha2 : a = 2 * (a / 2) := by omega
        conv_lhs => rhs; rw [ha2]
        rw [collatzT_two_mul]
        omega
      have hcb : 2 * collatzT b = b := by
        have hb2 : b = 2 * (b / 2) := by omega
        conv_lhs => rhs; rw [hb2]
        rw [collatzT_two_mul]
        omega
      rwa [hca, hcb] at hmul
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hca : 2 * collatzT a = 3 * a + 1 := by
        rw [collatzT_odd ha1]
        omega
      have hcb : 2 * collatzT b = 3 * b + 1 := by
        rw [collatzT_odd hb1]
        omega
      rw [hca, hcb] at hmul
      have hmul3 : 3 * a ≡ 3 * b [MOD 2 ^ (k + 1)] := Nat.ModEq.add_right_cancel' 1 hmul
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 :=
        Nat.Coprime.pow_left (k + 1) (by decide : Nat.Coprime 2 3)
      exact Nat.ModEq.cancel_left_of_coprime hcop hmul3

/-- Terras (1976) Fundamental Bijection Theorem: `parityBits k` induces a bijection
on `Fin (2 ^ k)`. -/
theorem terras_parityBits_bijective (k : ℕ) :
    Function.Bijective
      (fun x : Fin (2 ^ k) => (⟨parityBits k x.1, parityBits_lt k x.1⟩ : Fin (2 ^ k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro x y hxy
  have hval : parityBits k x.1 = parityBits k y.1 := congrArg Fin.val hxy
  have hmod : x.1 ≡ y.1 [MOD 2 ^ k] := parityBits_inj_mod hval
  change x.1 % 2 ^ k = y.1 % 2 ^ k at hmod
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
  exact Fin.ext hmod

/-- In every full residue block `[q * 2^k, (q + 1) * 2^k)`, the count of integers satisfying
`P (parityBits k n)` equals the count of vectors `v < 2^k` satisfying `P v`. -/
theorem terras_card_block_filter (k q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k)).filter (fun n => P (parityBits k n))).card =
      ((Finset.range (2 ^ k)).filter P).card := by
  have h1 :
      ((Finset.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k)).filter
        (fun n => P (parityBits k n))).card =
        ((Finset.range (2 ^ k)).filter (fun x => P (parityBits k x))).card := by
    refine Finset.card_bij (fun n _ => n - q * 2 ^ k) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      have hle : q * 2 ^ k ≤ n := hn.1.1
      have hlt : n < q * 2 ^ k + 2 ^ k := by
        simpa [Nat.succ_mul] using hn.1.2
      refine ⟨by omega, ?_⟩
      have hmod : n ≡ n - q * 2 ^ k [MOD 2 ^ k] := by
        change n % 2 ^ k = (n - q * 2 ^ k) % 2 ^ k
        have heq : n = (n - q * 2 ^ k) + q * 2 ^ k := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right]
      rw [← parityBits_modEq hmod]
      exact hn.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢
      refine ⟨q * 2 ^ k + x, ⟨⟨Nat.le_add_right _ _, by nlinarith⟩, ?_⟩, by omega⟩
      have hmod : q * 2 ^ k + x ≡ x [MOD 2 ^ k] := by
        change (q * 2 ^ k + x) % 2 ^ k = x % 2 ^ k
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      rw [parityBits_modEq hmod]
      exact hx.2
  rw [h1]
  refine Finset.card_bij (fun x _ => parityBits k x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨parityBits_lt k x, hx.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have hmod := parityBits_inj_mod hxy
    change x % 2 ^ k = y % 2 ^ k at hmod
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    obtain ⟨⟨x, hx⟩, hfx⟩ := (terras_parityBits_bijective k).2 ⟨v, hv.1⟩
    have hval : parityBits k x = v := congrArg Fin.val hfx
    refine ⟨x, ⟨hx, ?_⟩, hval⟩
    rw [hval]
    exact hv.2

/-- Exact `k`-step affine upper bound along compressed Collatz orbits:
`2^k * T^k(n) ≤ 3^c * n + (3^k - 2^k)`, where `c = oddStepCount k n`. -/
theorem collatzT_iter_affine_le (k n : ℕ) :
    2 ^ k * collatzT^[k] n ≤ 3 ^ oddStepCount k n * n + (3 ^ k - 2 ^ k) := by
  induction k generalizing n with
  | zero => simp [oddStepCount, bitPopcount]
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    have ih_n := ih (collatzT n)
    have hc : oddStepCount (k + 1) n = (n % 2) + oddStepCount k (collatzT n) :=
      oddStepCount_succ k n
    have hle_c : oddStepCount k (collatzT n) ≤ k := by
      simpa [oddStepCount] using bitPopcount_le k (parityBits k (collatzT n))
    have hpow23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
    have hpow3c : 3 ^ oddStepCount k (collatzT n) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hle_c
    by_cases hn : n % 2 = 0
    · have hcn : collatzT n = n / 2 := by
        have hn2 : n = 2 * (n / 2) := by omega
        conv_lhs => rw [hn2]
        rw [collatzT_two_mul]
      have hmul2 : 2 * (2 ^ k * collatzT^[k] (collatzT n)) ≤
          2 * (3 ^ oddStepCount k (collatzT n) * collatzT n + (3 ^ k - 2 ^ k)) :=
        Nat.mul_le_mul_left 2 ih_n
      have h2cn : 2 * collatzT n = n := by omega
      have h2left : 2 * (3 ^ oddStepCount k (collatzT n) * collatzT n) =
          3 ^ oddStepCount k (collatzT n) * n := by
        rw [mul_left_comm, h2cn]
      have hc0 : oddStepCount (k + 1) n = oddStepCount k (collatzT n) := by omega
      have hpow_succ2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hpow_succ3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      rw [hc0]
      omega
    · have hn1 : n % 2 = 1 := by omega
      have hcn : 2 * collatzT n = 3 * n + 1 := by
        rw [collatzT_odd hn1]
        omega
      have hmul2 : 2 * (2 ^ k * collatzT^[k] (collatzT n)) ≤
          2 * (3 ^ oddStepCount k (collatzT n) * collatzT n + (3 ^ k - 2 ^ k)) :=
        Nat.mul_le_mul_left 2 ih_n
      have h2left : 2 * (3 ^ oddStepCount k (collatzT n) * collatzT n) =
          3 ^ oddStepCount k (collatzT n) * (3 * n + 1) := by
        rw [mul_left_comm, hcn]
      have h3c : 3 ^ oddStepCount (k + 1) n = 3 * 3 ^ oddStepCount k (collatzT n) := by
        rw [hc, hn1, pow_add, pow_one]
      have hsplit : 3 ^ oddStepCount k (collatzT n) * (3 * n + 1) =
          3 ^ oddStepCount (k + 1) n * n + 3 ^ oddStepCount k (collatzT n) := by
        rw [mul_add, mul_one, h3c, ← mul_assoc, mul_comm 3 (3 ^ _), mul_assoc]
      have hpow_succ2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hpow_succ3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      omega

/-- Quantitative Terras stopping-time criterion: if `3^c < 2^k` and `3^k ≤ n`,
then `collatzT^[k] n < n`. -/
theorem terras_descent_of_small_oddCount {k n : ℕ} (h3 : 3 ^ oddStepCount k n < 2 ^ k)
    (hn : 3 ^ k ≤ n) : collatzT^[k] n < n := by
  have haff := collatzT_iter_affine_le k n
  have hdiff : (3 ^ oddStepCount k n + 1) ≤ 2 ^ k := h3
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hsub : (3 ^ k - 2 ^ k) + 2 ^ k = 3 ^ k := Nat.sub_add_cancel h23
  have h2pos : 0 < 2 ^ k := by positivity
  nlinarith

private lemma sum_range_two_mul (M : ℕ) (g : ℕ → ℕ) :
    ∑ v ∈ Finset.range (2 * M), g v =
      ∑ u ∈ Finset.range M, (g (2 * u) + g (2 * u + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

/-- Binomial identity over `k`-bit vectors sorted by `bitPopcount k v`. -/
theorem sum_terrasWeight (a b k : ℕ) :
    ∑ v ∈ Finset.range (2 ^ k), a ^ bitPopcount k v * b ^ (k - bitPopcount k v) =
      (a + b) ^ k := by
  induction k with
  | zero => simp [bitPopcount]
  | succ k ih =>
    rw [pow_succ', sum_range_two_mul]
    have hterm :
        ∀ u ∈ Finset.range (2 ^ k),
          a ^ bitPopcount (k + 1) (2 * u) * b ^ (k + 1 - bitPopcount (k + 1) (2 * u)) +
            a ^ bitPopcount (k + 1) (2 * u + 1) *
              b ^ (k + 1 - bitPopcount (k + 1) (2 * u + 1)) =
            (a + b) * (a ^ bitPopcount k u * b ^ (k - bitPopcount k u)) := by
      intro u _
      have hle := bitPopcount_le k u
      have hp0 : bitPopcount (k + 1) (2 * u) = bitPopcount k u := by
        simp only [bitPopcount, Nat.mul_mod_right, zero_add]
        congr 1
        omega
      have hp1 : bitPopcount (k + 1) (2 * u + 1) = 1 + bitPopcount k u := by
        simp only [bitPopcount]
        have hm : (2 * u + 1) % 2 = 1 := by omega
        have hd : (2 * u + 1) / 2 = u := by omega
        rw [hm, hd]
      rw [hp0, hp1]
      have hsub0 : k + 1 - bitPopcount k u = (k - bitPopcount k u) + 1 := by omega
      have hsub1 : k + 1 - (1 + bitPopcount k u) = k - bitPopcount k u := by omega
      rw [hsub0, hsub1, pow_succ', pow_add, pow_one]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih, pow_succ']

/-- Number of `k`-bit parity vectors `v < 2^k` failing the contraction threshold `3^c < 2^k`. -/
@[expose] def terrasBadCount (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun v => 2 ^ k ≤ 3 ^ bitPopcount k v)).card

/-- Explicit pure-`ℕ` binomial Chernoff bound for `k = 8 * m`:
`terrasBadCount (8 * m) * 84375 ^ m ≤ 65536 ^ m * 2 ^ (8 * m)`. -/
theorem terras_bad_count_bound (m : ℕ) (hm : 1 ≤ m) :
    terrasBadCount (8 * m) * 84375 ^ m ≤ 65536 ^ m * 2 ^ (8 * m) := by
  let S := (Finset.range (2 ^ (8 * m))).filter
    (fun v => 2 ^ (8 * m) ≤ 3 ^ bitPopcount (8 * m) v)
  have hconst :
      ∑ _v ∈ S, 84375 ^ m ≤
        ∑ v ∈ S, 5 ^ bitPopcount (8 * m) v * 3 ^ (8 * m - bitPopcount (8 * m) v) := by
    refine Finset.sum_le_sum ?_
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hc_le : bitPopcount (8 * m) v ≤ 8 * m := bitPopcount_le (8 * m) v
    have h5m_le : 5 * m ≤ bitPopcount (8 * m) v := by
      by_contra hlt
      have hle : bitPopcount (8 * m) v ≤ 5 * m := by omega
      have h3a : 3 ^ bitPopcount (8 * m) v ≤ 3 ^ (5 * m) :=
        Nat.pow_le_pow_right (by omega) hle
      have h3b : 3 ^ (5 * m) = 243 ^ m := by
        rw [pow_mul]
        norm_num
      have h2b : 2 ^ (8 * m) = 256 ^ m := by
        rw [pow_mul]
        norm_num
      have hlt2 : 243 ^ m < 256 ^ m :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    have h84375 : 84375 ^ m = 5 ^ (5 * m) * 3 ^ (3 * m) := by
      have hbase : (84375 : ℕ) = 5 ^ 5 * 3 ^ 3 := by norm_num
      rw [hbase, mul_pow, ← pow_mul, ← pow_mul]
    let d := bitPopcount (8 * m) v - 5 * m
    have hc_eq : bitPopcount (8 * m) v = 5 * m + d := by omega
    have h3m_eq : 3 * m = d + (8 * m - bitPopcount (8 * m) v) := by omega
    rw [h84375, hc_eq, h3m_eq, pow_add, pow_add, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [← hc_eq]
    refine Nat.mul_le_mul_right _ ?_
    exact Nat.pow_le_pow_left (by omega) d
  have hsub : S ⊆ Finset.range (2 ^ (8 * m)) := Finset.filter_subset _ _
  have hsum_sub :
      ∑ v ∈ S, 5 ^ bitPopcount (8 * m) v * 3 ^ (8 * m - bitPopcount (8 * m) v) ≤
        ∑ v ∈ Finset.range (2 ^ (8 * m)),
          5 ^ bitPopcount (8 * m) v * 3 ^ (8 * m - bitPopcount (8 * m) v) :=
    Finset.sum_le_sum_of_subset hsub
  have hbin := sum_terrasWeight 5 3 (8 * m)
  have hpow8 : (5 + 3) ^ (8 * m) = 65536 ^ m * 2 ^ (8 * m) := by
    have h8 : (5 + 3 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8, ← pow_mul]
    have h65536 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    rw [h65536, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hcard : ∑ _v ∈ S, (84375 ^ m : ℕ) = terrasBadCount (8 * m) * 84375 ^ m := by
    simp [terrasBadCount, S]
  omega

/-- Predicate: `n` drops strictly below itself in finitely many compressed `collatzT` steps. -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ k, collatzT^[k] n < n

/-- Number of positive integers `n ≤ N` with finite stopping time. -/
noncomputable def stoppingTimeCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter HasFiniteStoppingTime).card

private lemma card_blocks_bad_le (k Q : ℕ) :
    ((Finset.range (Q * 2 ^ k)).filter
      (fun n => 2 ^ k ≤ 3 ^ bitPopcount k (parityBits k n))).card =
      Q * terrasBadCount k := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.range ((Q + 1) * 2 ^ k) =
        Finset.range (Q * 2 ^ k) ∪ Finset.Ico (Q * 2 ^ k) ((Q + 1) * 2 ^ k) := by
      have hQ : (Q + 1) * 2 ^ k = Q * 2 ^ k + 2 ^ k := by ring
      have h2pos := Nat.zero_le (2 ^ k)
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, hQ]
      omega
    have hdisj :
        Disjoint (Finset.range (Q * 2 ^ k)) (Finset.Ico (Q * 2 ^ k) ((Q + 1) * 2 ^ k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hblk :
        ((Finset.Ico (Q * 2 ^ k) ((Q + 1) * 2 ^ k)).filter
          (fun n => 2 ^ k ≤ 3 ^ bitPopcount k (parityBits k n))).card =
          terrasBadCount k := by
      dsimp [terrasBadCount]
      convert terras_card_block_filter k Q (fun v => 2 ^ k ≤ 3 ^ bitPopcount k v)
    rw [ih, hblk]
    change Q * terrasBadCount k + terrasBadCount k = (Q + 1) * terrasBadCount k
    ring

/-- Upper bound on integers in `[1, N]` without verified stopping time by step `8 * m`. -/
theorem terras_not_stopping_card_le [DecidablePred HasFiniteStoppingTime]
    (m N : ℕ) (_hm : 1 ≤ m) :
    ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card ≤
      3 ^ (8 * m) + (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m) := by
  have hMpos : 0 < 2 ^ (8 * m) := by positivity
  let A := (Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)
  let B1 := Finset.range (3 ^ (8 * m))
  let B2 := (Finset.range ((N / 2 ^ (8 * m) + 1) * 2 ^ (8 * m))).filter
    (fun n => 2 ^ (8 * m) ≤ 3 ^ bitPopcount (8 * m) (parityBits (8 * m) n))
  have hsub : A ⊆ B1 ∪ B2 := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, B1, B2, Finset.mem_filter, Finset.mem_range]
    by_cases hsmall : n < 3 ^ (8 * m)
    · exact Or.inl hsmall
    · refine Or.inr ⟨?_, ?_⟩
      · have hlt : N < (N / 2 ^ (8 * m) + 1) * 2 ^ (8 * m) := by
          have hdiv := Nat.lt_div_mul_add hMpos (a := N)
          rw [Nat.succ_mul]
          exact hdiv
        omega
      · by_contra hlt3
        have hlt3' : 3 ^ oddStepCount (8 * m) n < 2 ^ (8 * m) := by
          simpa [oddStepCount] using Nat.lt_of_not_le hlt3
        have hdrop := terras_descent_of_small_oddCount hlt3' (Nat.le_of_not_lt hsmall)
        exact hn.2 ⟨8 * m, hdrop⟩
  have hle_union : A.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
  have hcard_union : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le B1 B2
  have hB1 : B1.card = 3 ^ (8 * m) := Finset.card_range (3 ^ (8 * m))
  have hB2 : B2.card = (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m) :=
    card_blocks_bad_le (8 * m) (N / 2 ^ (8 * m) + 1)
  change A.card ≤ 3 ^ (8 * m) + (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m)
  omega

/-- Terras (1976) Natural Density Theorem: almost all positive integers have finite Collatz
stopping time (natural density `1`). -/
theorem terras_natural_density_one :
    Filter.Tendsto (fun N : ℕ => (stoppingTimeCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
    (by norm_num : (65536 : ℝ) / 84375 < 1)
  let m := max 1 m0
  have hm1 : 1 ≤ m := le_max_left 1 m0
  have hm_pow : ((65536 : ℝ) / 84375) ^ m ≤ ((65536 : ℝ) / 84375) ^ m0 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 m0)
  have hm_lt : ((65536 : ℝ) / 84375) ^ m < ε / 2 := lt_of_le_of_lt hm_pow hm0
  let C : ℕ := 3 ^ (8 * m) + terrasBadCount (8 * m)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max 1 N0, fun N hN => ?_⟩
  have hNN0 : N0 ≤ N := le_trans (le_max_right 1 N0) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_left 1 N0) hN
    exact_mod_cast (by omega : 0 < N)
  have hN0_gt : (C : ℝ) / (ε / 2) < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast hNN0)
  have hC_lt : (C : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ (by positivity : 0 < ε / 2)] at hN0_gt
    nlinarith
  have hsum_card :
      stoppingTimeCount N +
          ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card = N := by
    have hunion : Finset.Icc 1 N =
        (Finset.Icc 1 N).filter HasFiniteStoppingTime ∪
          (Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hp : HasFiniteStoppingTime x <;> simp [hp]
    have hdisj :
        Disjoint ((Finset.Icc 1 N).filter HasFiniteStoppingTime)
          ((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hcard
    simpa [stoppingTimeCount] using hcard.symm
  have hbad_le :
      (((Finset.Icc 1 N).filter (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) ≤
        ((3 ^ (8 * m) + (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m) : ℕ) : ℝ) := by
    exact_mod_cast terras_not_stopping_card_le m N hm1
  have hdiv_le : ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (2 ^ (8 * m) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N (2 ^ (8 * m))
  have hB_bound : (terrasBadCount (8 * m) : ℝ) * (84375 : ℝ) ^ m ≤
      (65536 : ℝ) ^ m * (2 ^ (8 * m) : ℝ) := by
    exact_mod_cast terras_bad_count_bound m hm1
  have h2pow_pos : (0 : ℝ) < (2 ^ (8 * m) : ℝ) := by positivity
  have h84_pos : (0 : ℝ) < (84375 : ℝ) ^ m := by positivity
  have hBM :
      (terrasBadCount (8 * m) : ℝ) / (2 ^ (8 * m) : ℝ) ≤ ((65536 : ℝ) / 84375) ^ m := by
    rw [div_pow, div_le_div_iff₀ h2pow_pos h84_pos]
    exact hB_bound
  have hdiff : 1 - (stoppingTimeCount N : ℝ) / (N : ℝ) =
      (((Finset.Icc 1 N).filter
        (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) / (N : ℝ) := by
    have hsub : (N : ℝ) - (stoppingTimeCount N : ℝ) =
        (((Finset.Icc 1 N).filter
          (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) := by
      have hcast : (stoppingTimeCount N : ℝ) +
          (((Finset.Icc 1 N).filter
            (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum_card
      linarith
    rw [← hsub, sub_div, div_self (ne_of_gt hN_pos)]
  have hquot :
      ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (terrasBadCount (8 * m) : ℝ) / (N : ℝ) ≤
        (terrasBadCount (8 * m) : ℝ) / (2 ^ (8 * m) : ℝ) := by
    rw [div_le_div_iff₀ hN_pos h2pow_pos]
    calc
      ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (terrasBadCount (8 * m) : ℝ) * (2 ^ (8 * m) : ℝ)
        = (((N / 2 ^ (8 * m) : ℕ) : ℝ) * (2 ^ (8 * m) : ℝ)) *
            (terrasBadCount (8 * m) : ℝ) := by
              ring
      _ ≤ (N : ℝ) * (terrasBadCount (8 * m) : ℝ) :=
            Nat.cast_nonneg _ |> fun h0 => mul_le_mul_of_nonneg_right hdiv_le h0
      _ = (terrasBadCount (8 * m) : ℝ) * (N : ℝ) := by ring
  have hnonneg : 0 ≤ 1 - (stoppingTimeCount N : ℝ) / (N : ℝ) := by
    rw [hdiff]
    positivity
  have hdist : dist ((stoppingTimeCount N : ℝ) / (N : ℝ)) 1 < ε := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnonneg, hdiff]
    have hnum_split :
        ((3 ^ (8 * m) + (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m) : ℕ) : ℝ) =
          (C : ℝ) + ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (terrasBadCount (8 * m) : ℝ) := by
      dsimp [C]
      push_cast
      ring
    have hbad_div :
        (((Finset.Icc 1 N).filter
            (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) / (N : ℝ) ≤
          (C : ℝ) / (N : ℝ) +
            ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (terrasBadCount (8 * m) : ℝ) / (N : ℝ) := by
      calc
        (((Finset.Icc 1 N).filter
            (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) / (N : ℝ)
          ≤ ((3 ^ (8 * m) +
              (N / 2 ^ (8 * m) + 1) * terrasBadCount (8 * m) : ℕ) : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right hbad_le hN_pos.le
        _ = (C : ℝ) / (N : ℝ) +
              ((N / 2 ^ (8 * m) : ℕ) : ℝ) * (terrasBadCount (8 * m) : ℝ) / (N : ℝ) := by
              rw [hnum_split, add_div]
    linarith
  exact hdist

end CollatzLab
