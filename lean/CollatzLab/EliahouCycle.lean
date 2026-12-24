/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.TerrasDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Eliahou (1993) Collatz Cycle Length Lower Bounds via Continued Fractions of $\log_2 3$

This module formalizes Eliahou's exact cyclic product identity for periodic orbits of the
compressed Collatz map `collatzT`, derives the general Farey convergent / semiconvergent lower
bound theorem `eliahou_farey_lower_bound`, builds a reflected binary-tree descent verifier
below `27200`, and proves unconditionally in the Lean 4 kernel that any non-trivial Collatz
cycle must have at least `306` odd steps (`485` total compressed steps), plus the conditional
`971` odd / `1539` compressed bound assuming minimum element `≥ 416000`.
-/

public section

namespace CollatzLab

/-- A periodic orbit `(x, N)` under compressed Collatz `collatzT` starting at `x ≥ 1`
with period `N ≥ 1`. -/
structure IsCollatzCycle (x N : ℕ) : Prop where
  hx : 1 ≤ x
  hN : 1 ≤ N
  period : collatzT^[N] x = x

lemma collatzT_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzT n := by
  by_cases h : n % 2 = 0
  · simp [collatzT, h]
    omega
  · simp [collatzT, h]
    omega

lemma collatzT_iter_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ collatzT^[j] n := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact collatzT_pos ih

private lemma card_filter_range_succ (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (k + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((Finset.range k).filter (fun j => P (j + 1))).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.range (k + 1)).filter P) (fun j => j = 0)
  have h0 : (((Finset.range (k + 1)).filter P).filter (fun j => j = 0)).card =
      if P 0 then 1 else 0 := by
    by_cases hp0 : P 0
    · simp only [hp0, ↓reduceIte]
      have heq : ((Finset.range (k + 1)).filter P).filter (fun j => j = 0) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hj⟩; exact hj
        · rintro rfl; exact ⟨⟨Nat.succ_pos k, hp0⟩, rfl⟩
      rw [heq, Finset.card_singleton]
    · simp only [hp0, ↓reduceIte]
      have heq : ((Finset.range (k + 1)).filter P).filter (fun j => j = 0) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hpj⟩, rfl⟩
        exact hp0 hpj
      rw [heq, Finset.card_empty]
  have hpos : (((Finset.range (k + 1)).filter P).filter (fun j => ¬ j = 0)).card =
      ((Finset.range k).filter (fun j => P (j + 1))).card := by
    refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hjk, hpj⟩, hne⟩
      refine ⟨by omega, ?_⟩
      have hj_eq : j - 1 + 1 = j := by omega
      rwa [hj_eq]
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨j + 1, ⟨⟨by omega, hj.2⟩, by omega⟩, by omega⟩
  rw [← hpart, h0, hpos]

/-- `oddStepCount N x` equals the number of odd indices `j < N` along the `collatzT` orbit. -/
theorem oddStepCount_eq_filter_card (N x : ℕ) :
    oddStepCount N x = ((Finset.range N).filter (fun j => (collatzT^[j] x) % 2 = 1)).card := by
  induction N generalizing x with
  | zero => simp [oddStepCount, bitPopcount]
  | succ k ih =>
    rw [oddStepCount_succ, ih (collatzT x)]
    have hstep := card_filter_range_succ k (fun j => (collatzT^[j] x) % 2 = 1)
    have hshift : ((Finset.range k).filter (fun j => (collatzT^[j + 1] x) % 2 = 1)).card =
        ((Finset.range k).filter (fun j => (collatzT^[j] (collatzT x)) % 2 = 1)).card := by
      congr 1
    have h0 : x % 2 = if (collatzT^[0] x) % 2 = 1 then 1 else 0 := by
      by_cases hx : x % 2 = 1
      · simp [hx]
      · simp [hx]
        omega
    rw [hstep, hshift, h0]

private lemma two_mul_collatzT_even {y : ℕ} (hy : y % 2 = 0) : 2 * collatzT y = y := by
  simp [collatzT, hy]
  omega

private lemma two_mul_collatzT_odd {y : ℕ} (hy : y % 2 = 1) : 2 * collatzT y = 3 * y + 1 := by
  simp [collatzT, hy]
  omega

private lemma collatzT_iter_prod_eq (t x : ℕ) :
    2 ^ t * (Finset.range t).prod (fun j => collatzT^[j + 1] x) =
      ((Finset.range t).filter (fun j => (collatzT^[j] x) % 2 = 0)).prod
          (fun j => collatzT^[j] x) *
        ((Finset.range t).filter (fun j => (collatzT^[j] x) % 2 = 1)).prod
          (fun j => 3 * collatzT^[j] x + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hlhs : 2 ^ t * 2 * ((Finset.range t).prod (fun j => collatzT^[j + 1] x) *
        collatzT^[t + 1] x) =
        (2 ^ t * (Finset.range t).prod (fun j => collatzT^[j + 1] x)) *
          (2 * collatzT^[t + 1] x) := by ring
    rw [hlhs, ih]
    have hnotin : t ∉ Finset.range t := by simp
    have hrange : Finset.range (t + 1) = insert t (Finset.range t) := Finset.range_add_one
    by_cases ht : (collatzT^[t] x) % 2 = 0
    · have hstep : 2 * collatzT^[t + 1] x = collatzT^[t] x := by
        rw [Function.iterate_succ_apply']
        exact two_mul_collatzT_even ht
      rw [hstep, hrange, Finset.filter_insert, Finset.filter_insert]
      simp [ht]
      ring
    · have ht1 : (collatzT^[t] x) % 2 = 1 := by omega
      have hstep : 2 * collatzT^[t + 1] x = 3 * collatzT^[t] x + 1 := by
        rw [Function.iterate_succ_apply']
        exact two_mul_collatzT_odd ht1
      rw [hstep, hrange, Finset.filter_insert, Finset.filter_insert]
      simp [ht1]
      ring

/-- Eliahou's exact cycle product identity:
`2 ^ N * ∏_{j odd} T^[j] x = ∏_{j odd} (3 * T^[j] x + 1)`. -/
theorem eliahou_cycle_product_eq {x N : ℕ} (hc : IsCollatzCycle x N) :
    2 ^ N * ((Finset.range N).filter (fun j => (collatzT^[j] x) % 2 = 1)).prod
        (fun j => collatzT^[j] x) =
      ((Finset.range N).filter (fun j => (collatzT^[j] x) % 2 = 1)).prod
        (fun j => 3 * collatzT^[j] x + 1) := by
  let f : ℕ → ℕ := fun j => collatzT^[j] x
  let E : Finset ℕ := (Finset.range N).filter (fun j => f j % 2 = 0)
  let O : Finset ℕ := (Finset.range N).filter (fun j => f j % 2 = 1)
  have hshift_prod : (Finset.range N).prod (fun j => collatzT^[j + 1] x) =
      (Finset.range N).prod f := by
    have hN1 := hc.hN
    have hN0 : N ≠ 0 := by omega
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hper : collatzT^[M + 1] x = f 0 := by
      simpa [f] using hc.period
    rw [hper]
  have hpart_prod : (Finset.range N).prod f = E.prod f * O.prod f := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range N)
      (fun j => f j % 2 = 0) f
    have hO : (Finset.range N).filter (fun j => ¬ (f j % 2 = 0)) = O := by
      ext j
      simp only [Finset.mem_filter, O]
      constructor <;> rintro ⟨hj, hm⟩ <;> exact ⟨hj, by omega⟩
    rw [hO] at hsplit
    exact hsplit.symm
  have hE_pos : 0 < E.prod f := by
    refine Finset.prod_pos ?_
    intro j _
    exact collatzT_iter_pos hc.hx j
  have hid := collatzT_iter_prod_eq N x
  rw [hshift_prod, hpart_prod] at hid
  have hEq : E.prod f * (2 ^ N * O.prod f) = E.prod f * O.prod (fun j => 3 * f j + 1) := by
    calc
      E.prod f * (2 ^ N * O.prod f) = 2 ^ N * (E.prod f * O.prod f) := by ring
      _ = E.prod f * O.prod (fun j => 3 * f j + 1) := hid
  exact Nat.mul_left_cancel hE_pos hEq

private lemma prod_lt_add_one_of_nonempty {O : Finset ℕ} (hO : O.Nonempty) (f : ℕ → ℕ)
    (hf : ∀ j ∈ O, 1 ≤ f j) :
    O.prod (fun j => 3 * f j) < O.prod (fun j => 3 * f j + 1) := by
  rcases hO with ⟨j0, hj0⟩
  have heq1 : O.prod (fun j => 3 * f j) = (3 * f j0) * (O.erase j0).prod (fun j => 3 * f j) :=
    (Finset.mul_prod_erase O (fun j => 3 * f j) hj0).symm
  have heq2 : O.prod (fun j => 3 * f j + 1) =
      (3 * f j0 + 1) * (O.erase j0).prod (fun j => 3 * f j + 1) :=
    (Finset.mul_prod_erase O (fun j => 3 * f j + 1) hj0).symm
  have hpos_tail : 0 < (O.erase j0).prod (fun j => 3 * f j) := by
    refine Finset.prod_pos ?_
    intro j hj
    have hfj := hf j (Finset.erase_subset j0 O hj)
    omega
  have hle_tail : (O.erase j0).prod (fun j => 3 * f j) ≤
      (O.erase j0).prod (fun j => 3 * f j + 1) := by
    refine Finset.prod_le_prod ?_
    intro j _
    omega
  rw [heq1, heq2]
  nlinarith

/-- Eliahou's fundamental lower/upper bracket for any Collatz cycle whose orbit elements
are all at least `m ≥ 1`. -/
theorem eliahou_cycle_bounds {x N m : ℕ} (hc : IsCollatzCycle x N) (_hm1 : 1 ≤ m)
    (hm : ∀ j < N, m ≤ collatzT^[j] x) :
    1 ≤ oddStepCount N x ∧
      3 ^ oddStepCount N x < 2 ^ N ∧
      2 ^ N * m ^ oddStepCount N x ≤ (3 * m + 1) ^ oddStepCount N x := by
  let f : ℕ → ℕ := fun j => collatzT^[j] x
  let O : Finset ℕ := (Finset.range N).filter (fun j => f j % 2 = 1)
  have hk_eq : oddStepCount N x = O.card := oddStepCount_eq_filter_card N x
  have hprod := eliahou_cycle_product_eq hc
  have hO_pos : 0 < O.prod f := by
    refine Finset.prod_pos ?_
    intro j _
    exact collatzT_iter_pos hc.hx j
  have hO_ne : O.Nonempty := by
    by_contra hne
    have hO_emp : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hprod' : 2 ^ N * 1 = 1 := by
      simpa [O, f, hO_emp] using hprod
    have hN := hc.hN
    have h2N : 2 ≤ 2 ^ N := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN
    omega
  have hk_pos : 1 ≤ oddStepCount N x := by
    rw [hk_eq]
    exact Finset.one_le_card.mpr hO_ne
  have h3_lt : 3 ^ oddStepCount N x < 2 ^ N := by
    have hmul_eq : O.prod (fun j => 3 * f j) = 3 ^ O.card * O.prod f := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hlt_prod : O.prod (fun j => 3 * f j) < O.prod (fun j => 3 * f j + 1) := by
      refine prod_lt_add_one_of_nonempty hO_ne f ?_
      intro j _
      exact collatzT_iter_pos hc.hx j
    have hlt' : 3 ^ O.card * O.prod f < 2 ^ N * O.prod f := by
      calc
        3 ^ O.card * O.prod f = O.prod (fun j => 3 * f j) := hmul_eq.symm
        _ < O.prod (fun j => 3 * f j + 1) := hlt_prod
        _ = 2 ^ N * O.prod f := hprod.symm
    rw [hk_eq]
    exact (Nat.mul_lt_mul_right hO_pos).mp hlt'
  have hm_le : 2 ^ N * m ^ oddStepCount N x ≤ (3 * m + 1) ^ oddStepCount N x := by
    have hlhs : O.prod f * (2 ^ N * m ^ O.card) =
        O.prod (fun j => m * (3 * f j + 1)) := by
      calc
        O.prod f * (2 ^ N * m ^ O.card)
          = m ^ O.card * (2 ^ N * O.prod f) := by ring
        _ = O.prod (fun _ => m) * O.prod (fun j => 3 * f j + 1) := by
              rw [Finset.prod_const, hprod]
        _ = O.prod (fun j => m * (3 * f j + 1)) := by
              rw [← Finset.prod_mul_distrib]
    have hrhs : O.prod f * (3 * m + 1) ^ O.card =
        O.prod (fun j => (3 * m + 1) * f j) := by
      rw [mul_comm, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hle_prod : O.prod (fun j => m * (3 * f j + 1)) ≤
        O.prod (fun j => (3 * m + 1) * f j) := by
      refine Finset.prod_le_prod ?_
      intro j hj
      have hj_lt : j < N := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hmj : m ≤ f j := hm j hj_lt
      nlinarith
    have hle_mul : O.prod f * (2 ^ N * m ^ O.card) ≤ O.prod f * (3 * m + 1) ^ O.card := by
      rw [hlhs, hrhs]
      exact hle_prod
    rw [hk_eq]
    exact Nat.le_of_mul_le_mul_left hle_mul hO_pos
  exact ⟨hk_pos, h3_lt, hm_le⟩

/-- General Farey convergent / semiconvergent cycle lower bound (Eliahou 1993):
from `2^p < 3^q`, `p' * q = p * q' + 1`, and `(3m + 1)^q' < 2^p' * m^q'`, every Collatz cycle
with minimum element `≥ m` has `q + q' ≤ oddStepCount N x` and `p + p' ≤ N`. -/
theorem eliahou_farey_lower_bound {x N m p q p' q' : ℕ}
    (hc : IsCollatzCycle x N) (hm1 : 1 ≤ m) (hm : ∀ j < N, m ≤ collatzT^[j] x)
    (hq : 1 ≤ q) (h_lo : 2 ^ p < 3 ^ q) (h_farey : p' * q = p * q' + 1)
    (h_m : (3 * m + 1) ^ q' < 2 ^ p' * m ^ q') :
    q + q' ≤ oddStepCount N x ∧ p + p' ≤ N := by
  rcases eliahou_cycle_bounds hc hm1 hm with ⟨hk_pos, h3_lt, hm_le⟩
  set k := oddStepCount N x
  have h2pk : 2 ^ (p * k) < 2 ^ (N * q) := by
    calc
      2 ^ (p * k) = (2 ^ p) ^ k := by rw [pow_mul]
      _ < (3 ^ q) ^ k := Nat.pow_lt_pow_left h_lo (by omega)
      _ = (3 ^ k) ^ q := by rw [← pow_mul, mul_comm q k, pow_mul]
      _ < (2 ^ N) ^ q := Nat.pow_lt_pow_left h3_lt (by omega)
      _ = 2 ^ (N * q) := by rw [← pow_mul]
  have hpk_lt : p * k < N * q := by
    by_contra hle
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hle)
    omega
  have hpk_succ : p * k + 1 ≤ N * q := hpk_lt
  have hNq'_mul : 2 ^ (N * q') * m ^ (k * q') < 2 ^ (p' * k) * m ^ (k * q') := by
    calc
      2 ^ (N * q') * m ^ (k * q') = (2 ^ N * m ^ k) ^ q' := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ ((3 * m + 1) ^ k) ^ q' := Nat.pow_le_pow_left hm_le q'
      _ = ((3 * m + 1) ^ q') ^ k := by rw [← pow_mul, mul_comm k q', pow_mul]
      _ < (2 ^ p' * m ^ q') ^ k := Nat.pow_lt_pow_left h_m (by omega)
      _ = 2 ^ (p' * k) * m ^ (k * q') := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q' k]
  have hm_pow_pos : 0 < m ^ (k * q') := Nat.pow_pos hm1
  have h2Nq' : 2 ^ (N * q') < 2 ^ (p' * k) := (Nat.mul_lt_mul_right hm_pow_pos).mp hNq'_mul
  have hNq'_lt : N * q' < p' * k := by
    by_contra hle
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hle)
    omega
  have hNq'_succ : N * q' + 1 ≤ p' * k := hNq'_lt
  have h1q' : q' * (p * k + 1) ≤ q' * (N * q) := Nat.mul_le_mul_left q' hpk_succ
  have h2q : q * (N * q' + 1) ≤ q * (p' * k) := Nat.mul_le_mul_left q hNq'_succ
  have hk_bound : q + q' ≤ k := by
    have hdet : q * (p' * k) = p * q' * k + k := by
      calc
        q * (p' * k) = (p' * q) * k := by ring
        _ = (p * q' + 1) * k := by rw [h_farey]
        _ = p * q' * k + k := by ring
    nlinarith
  have h1p' : p' * (p * k + 1) ≤ p' * (N * q) := Nat.mul_le_mul_left p' hpk_succ
  have h2p : p * (N * q' + 1) ≤ p * (p' * k) := Nat.mul_le_mul_left p hNq'_succ
  have hN_bound : p + p' ≤ N := by
    have hdet : p' * (N * q) = p * N * q' + N := by
      calc
        p' * (N * q) = N * (p' * q) := by ring
        _ = N * (p * q' + 1) := by rw [h_farey]
        _ = p * N * q' + N := by ring
    nlinarith
  exact ⟨hk_bound, hN_bound⟩

/-- Any non-trivial Collatz cycle must stay at or above `M` whenever integers `< M` reach `1`. -/
theorem nontrivial_cycle_min_ge {x N M : ℕ} (hc : IsCollatzCycle x N)
    (hnt : ¬ CollatzReachesOne x)
    (hconv : ∀ n, 1 ≤ n → n < M → CollatzReachesOne n) :
    ∀ j < N, M ≤ collatzT^[j] x := by
  intro j _
  by_contra hlt
  have hpos : 1 ≤ collatzT^[j] x := collatzT_iter_pos hc.hx j
  rcases hconv (collatzT^[j] x) hpos (Nat.lt_of_not_le hlt) with ⟨s, hs⟩
  apply hnt
  refine ⟨s + j, ?_⟩
  rwa [Function.iterate_add_apply]

/-- Inner bounded-fuel loop checking whether `cur` descends strictly below `target`. -/
@[expose] def checkDescendLoop (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
    let nxt := collatzT cur
    if nxt < target then true
    else checkDescendLoop target f nxt

/-- Binary-tree range checker testing `checkDescendLoop (4*k + 3) fuel (4*k + 3)` for
all `k ∈ [start, start + len)`. -/
@[expose] def checkDescendTree (loopFuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => len == 0
  | fuel + 1, start, len =>
    if len == 0 then true
    else if len == 1 then checkDescendLoop (4 * start + 3) loopFuel (4 * start + 3)
    else
      let mid := len / 2
      checkDescendTree loopFuel fuel start mid &&
        checkDescendTree loopFuel fuel (start + mid) (len - mid)

private lemma checkDescendLoop_sound (target : ℕ) :
    ∀ (f cur : ℕ), checkDescendLoop target f cur = true →
      ∃ s : ℕ, collatzT^[s] cur < target := by
  intro f
  induction f with
  | zero =>
    intro cur h
    simp [checkDescendLoop] at h
  | succ f ih =>
    intro cur h
    simp only [checkDescendLoop] at h
    by_cases hlt : collatzT cur < target
    · exact ⟨1, by simpa using hlt⟩
    · simp only [hlt, ↓reduceIte] at h
      rcases ih (collatzT cur) h with ⟨s, hs⟩
      exact ⟨s + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma checkDescendTree_sound (loopFuel : ℕ) :
    ∀ (fuel start len : ℕ),
      checkDescendTree loopFuel fuel start len = true →
      ∀ k, start ≤ k → k < start + len →
        ∃ s : ℕ, collatzT^[s] (4 * k + 3) < 4 * k + 3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h k hk1 hk2
    simp only [checkDescendTree, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro start len h k hk1 hk2
    by_cases h0 : len = 0
    · omega
    · by_cases h1 : len = 1
      · simp only [checkDescendTree, beq_iff_eq, h1, ↓reduceIte] at h
        have hka : k = start := by omega
        subst hka
        exact checkDescendLoop_sound (4 * k + 3) loopFuel (4 * k + 3) h
      · simp only [checkDescendTree, beq_iff_eq, h0, h1, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : k < start + len / 2
        · exact ih start (len / 2) h.1 k hk1 hlt
        · exact ih (start + len / 2) (len - len / 2) h.2 k (by omega) (by omega)

private lemma check_descend_mod4_3_shard0 :
    checkDescendTree 110 12 0 1700 = true := by rfl

private lemma check_descend_mod4_3_shard1 :
    checkDescendTree 110 12 1700 1700 = true := by rfl

private lemma check_descend_mod4_3_shard2 :
    checkDescendTree 110 12 3400 1700 = true := by rfl

private lemma check_descend_mod4_3_shard3 :
    checkDescendTree 110 12 5100 1700 = true := by rfl

private lemma descend_mod4_3_lt_6800 (k : ℕ) (hk : k < 6800) :
    ∃ s : ℕ, collatzT^[s] (4 * k + 3) < 4 * k + 3 := by
  by_cases h0 : k < 1700
  · exact checkDescendTree_sound 110 12 0 1700 check_descend_mod4_3_shard0 k (by omega) h0
  · by_cases h1 : k < 3400
    · exact checkDescendTree_sound 110 12 1700 1700 check_descend_mod4_3_shard1 k (by omega) h1
    · by_cases h2 : k < 5100
      · exact checkDescendTree_sound 110 12 3400 1700 check_descend_mod4_3_shard2 k (by omega) h2
      · exact checkDescendTree_sound 110 12 5100 1700 check_descend_mod4_3_shard3 k (by omega)
          (by omega)

/-- Every positive integer `n < 27200` reaches `1` under `collatzT` (verified inside the kernel
by reflected mod-4 strong induction). -/
theorem collatzReachesOne_lt_27200 : ∀ n, 1 ≤ n → n < 27200 → CollatzReachesOne n := by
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
      · by_cases hm4 : n % 4 = 1
        · have hk1 : 1 ≤ n / 4 := by omega
          have hstep1 : collatzT n = (3 * n + 1) / 2 := collatzT_odd (by omega)
          have hstep2_even : ((3 * n + 1) / 2) % 2 = 0 := by omega
          have hstep2 : collatzT^[2] n = (3 * (n / 4) + 1) := by
            simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, hstep1]
            have hdiv : collatzT ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := by
              simp [collatzT, hstep2_even]
            rw [hdiv]
            omega
          have hdrop_lt : 3 * (n / 4) + 1 < n := by omega
          have hdrop_pos : 1 ≤ 3 * (n / 4) + 1 := by omega
          rcases ih (3 * (n / 4) + 1) hdrop_lt hdrop_pos (by omega) with ⟨s, hs⟩
          exact ⟨s + 2, by rwa [Function.iterate_add_apply, hstep2]⟩
        · have hmod3 : n % 4 = 3 := by omega
          have hk_lt : n / 4 < 6800 := by omega
          rcases descend_mod4_3_lt_6800 (n / 4) hk_lt with ⟨t, ht⟩
          have hnq : 4 * (n / 4) + 3 = n := by omega
          rw [hnq] at ht
          have ht_pos : 1 ≤ collatzT^[t] n := collatzT_iter_pos hn1 t
          rcases ih (collatzT^[t] n) ht ht_pos (by omega) with ⟨s, hs⟩
          exact ⟨s + t, by rwa [Function.iterate_add_apply]⟩

/-- Unconditional Eliahou (1993) theorem in Lean 4: any non-trivial Collatz cycle must have at
least `306` odd steps and `485` total compressed steps (`84/53` and `401/253` Farey pair). -/
theorem eliahou_nontrivial_cycle_ge_306 {x N : ℕ} (hc : IsCollatzCycle x N)
    (hnt : ¬ CollatzReachesOne x) :
    306 ≤ oddStepCount N x ∧ 485 ≤ N := by
  have hm : ∀ j < N, 27200 ≤ collatzT^[j] x :=
    nontrivial_cycle_min_ge hc hnt collatzReachesOne_lt_27200
  have h_lo : 2 ^ 84 < 3 ^ 53 := by norm_num
  have h_farey : 401 * 53 = 84 * 253 + 1 := by norm_num
  have h_m : (3 * 27200 + 1) ^ 253 < 2 ^ 401 * 27200 ^ 253 := by
    have hlhs : (3 * 27200 + 1) ^ 253 = (81601 ^ 126) * 81601 ^ 127 := by
      have h81 : 3 * 27200 + 1 = 81601 := by norm_num
      rw [h81, ← pow_add]
    have hrhs : 2 ^ 401 * 27200 ^ 253 =
        ((2 ^ 134) * (2 ^ 134) * (2 ^ 133)) * ((27200 ^ 126) * 27200 ^ 127) := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [hlhs, hrhs]
    norm_num
  exact eliahou_farey_lower_bound hc (by omega) hm (by omega) h_lo h_farey h_m

/-- Conditional Eliahou (1993) bound: assuming all cycle elements are at least `416000`,
any cycle must have at least `971` odd steps and `1539` compressed steps. -/
theorem eliahou_nontrivial_cycle_ge_971_of_min {x N : ℕ} (hc : IsCollatzCycle x N)
    (hm : ∀ j < N, 416000 ≤ collatzT^[j] x) :
    971 ≤ oddStepCount N x ∧ 1539 ≤ N := by
  have h_lo : 2 ^ 1054 < 3 ^ 665 := by
    have hlhs : 2 ^ 1054 = ((((2 ^ 131) ^ 2) ^ 2) ^ 2) * 2 ^ 6 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    have hrhs : 3 ^ 665 = ((((3 ^ 83) ^ 2) ^ 2) ^ 2) * 3 ^ 1 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    rw [hlhs, hrhs]
    norm_num
  have h_farey : 485 * 665 = 1054 * 306 + 1 := by norm_num
  have h_m : (3 * 416000 + 1) ^ 306 < 2 ^ 485 * 416000 ^ 306 := by
    have hlhs : (3 * 416000 + 1) ^ 306 =
        (1248001 ^ 153) * (1248001 ^ 153) := by
      have h12 : 3 * 416000 + 1 = 1248001 := by norm_num
      rw [h12, ← pow_add]
    have hrhs : 2 ^ 485 * 416000 ^ 306 =
        (((2 ^ 162) * (2 ^ 162)) * (2 ^ 161)) * ((416000 ^ 153) * (416000 ^ 153)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [hlhs, hrhs]
    norm_num
  exact eliahou_farey_lower_bound hc (by omega) hm (by omega) h_lo h_farey h_m

end CollatzLab

end
