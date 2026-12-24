/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.KLReflect
import Mathlib.Tactic.NormNum

/-!
# Steiner (1977) 1-Circuit Reduction and Reflected Kernel Exclusion

This module formalizes Steiner's 1-circuit cycle reduction for compressed Collatz orbits
(`collatzT`), derives the exact 1-circuit divisor equation
`(2 ^ (a + b) - 3 ^ a) * x = 3 ^ a - 2 ^ a` and tight exponential bounds
`3 ^ a < 2 ^ (a + b) < 2 * 3 ^ a`, characterizes the unique trivial 1-circuit `(1, 1, 1)`,
and rules out all non-trivial 1-circuits with `a ≤ 500` inside the Lean 4 kernel via
`KLReflect.checkRange`.
-/

public section

namespace CollatzLab

/-- A compressed Collatz 1-circuit `(x, a, b)` starts at `x ≥ 1`, performs `a ≥ 1` odd
compressed steps to `y = collatzT^[a] x`, then `b ≥ 1` even compressed steps back to `x`. -/
structure IsOneCircuit (x a b : ℕ) : Prop where
  hx : 1 ≤ x
  ha : 1 ≤ a
  hb : 1 ≤ b
  odd_steps : ∀ j < a, (collatzT^[j] x) % 2 = 1
  even_steps : ∀ j < b, (collatzT^[j] (collatzT^[a] x)) % 2 = 0
  period : collatzT^[b] (collatzT^[a] x) = x

/-- The unique trivial 1-circuit `1 -> 2 -> 1` (`a = 1, b = 1`). -/
theorem steiner_trivial_exists : IsOneCircuit 1 1 1 where
  hx := le_refl 1
  ha := le_refl 1
  hb := le_refl 1
  odd_steps := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    decide
  even_steps := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    decide
  period := by decide

/-- Exact affine invariant along `a` consecutive odd steps of `collatzT`. -/
theorem collatzT_odd_run (x a : ℕ)
    (hodd : ∀ j < a, (collatzT^[j] x) % 2 = 1) :
    ∀ j ≤ a, 2 ^ j * (collatzT^[j] x + 1) = 3 ^ j * (x + 1) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < a := by omega
    have hm : (collatzT^[j] x) % 2 = 1 := hodd j hj_lt
    have hstep : 2 * (collatzT (collatzT^[j] x) + 1) = 3 * (collatzT^[j] x + 1) := by
      rw [collatzT_odd hm]
      omega
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep, mul_left_comm,
      ih (by omega), ← mul_assoc, ← pow_succ']

/-- Exact scaling invariant along `b` consecutive even steps of `collatzT`. -/
theorem collatzT_even_run (y b : ℕ)
    (heven : ∀ j < b, (collatzT^[j] y) % 2 = 0) :
    ∀ j ≤ b, 2 ^ j * collatzT^[j] y = y := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < b := by omega
    have hq : collatzT^[j] y = 2 * (collatzT^[j] y / 2) := by
      have hm := heven j hj_lt
      omega
    have hstep : 2 * collatzT (collatzT^[j] y) = collatzT^[j] y := by
      rw [hq, collatzT_two_mul]
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
    exact ih (by omega)

/-- Steiner's exact 1-circuit Diophantine equation `(2 ^ (a + b) - 3 ^ a) * x = 3 ^ a - 2 ^ a`. -/
theorem steiner_one_circuit_eq {x a b : ℕ} (hc : IsOneCircuit x a b) :
    3 ^ a < 2 ^ (a + b) ∧ 2 ^ a ≤ 3 ^ a ∧ (2 ^ (a + b) - 3 ^ a) * x = 3 ^ a - 2 ^ a := by
  have hodd := collatzT_odd_run x a hc.odd_steps a (le_refl a)
  have heven := collatzT_even_run (collatzT^[a] x) b hc.even_steps b (le_refl b)
  rw [hc.period] at heven
  have hcomb : 2 ^ (a + b) * x + 2 ^ a = 3 ^ a * x + 3 ^ a := by
    have h1 : 2 ^ a * (collatzT^[a] x + 1) = 2 ^ (a + b) * x + 2 ^ a := by
      calc
        2 ^ a * (collatzT^[a] x + 1) = 2 ^ a * (2 ^ b * x + 1) := by rw [heven]
        _ = 2 ^ (a + b) * x + 2 ^ a := by rw [mul_add, ← mul_assoc, ← pow_add, mul_one]
    have h2 : 3 ^ a * (x + 1) = 3 ^ a * x + 3 ^ a := by rw [mul_add, mul_one]
    rw [← h1, hodd, h2]
  have ha_ne : a ≠ 0 := by have := hc.ha; omega
  have h23 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by omega) ha_ne
  have hlt : 3 ^ a < 2 ^ (a + b) := by
    by_contra hle
    have hle' : 2 ^ (a + b) ≤ 3 ^ a := Nat.le_of_not_lt hle
    have hmul : 2 ^ (a + b) * x ≤ 3 ^ a * x := Nat.mul_le_mul_right x hle'
    omega
  refine ⟨hlt, Nat.le_of_lt h23, ?_⟩
  rw [Nat.sub_mul]
  have h3le : 3 ^ a * x ≤ 2 ^ (a + b) * x := Nat.mul_le_mul_right x (Nat.le_of_lt hlt)
  omega

/-- Tight exponential brackets for any 1-circuit:
`3 ^ a < 2 ^ (a + b) < 2 * 3 ^ a` and `b ≤ a`. -/
theorem steiner_bounds {x a b : ℕ} (hc : IsOneCircuit x a b) :
    3 ^ a < 2 ^ (a + b) ∧ 2 ^ (a + b) < 2 * 3 ^ a ∧ b ≤ a := by
  rcases steiner_one_circuit_eq hc with ⟨hlt, h23, heq⟩
  have hpos2a : 0 < 2 ^ a := by positivity
  have hmul : 2 ^ (a + b) - 3 ^ a ≤ 3 ^ a - 2 ^ a := by
    calc
      2 ^ (a + b) - 3 ^ a = (2 ^ (a + b) - 3 ^ a) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ (a + b) - 3 ^ a) * x := Nat.mul_le_mul_left _ hc.hx
      _ = 3 ^ a - 2 ^ a := heq
  have hhi : 2 ^ (a + b) < 2 * 3 ^ a := by omega
  refine ⟨hlt, hhi, ?_⟩
  by_contra hba
  have hab : 2 * a + 1 ≤ a + b := by omega
  have h3lt4 : 3 ^ a < 2 ^ (2 * a) := by
    have h4 : (2 ^ 2) ^ a = 2 ^ (2 * a) := by rw [← pow_mul]
    rw [← h4]
    have := hc.ha
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have hpow : 2 ^ (2 * a + 1) ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) hab
  have h2pow : 2 ^ (2 * a + 1) = 2 * 2 ^ (2 * a) := by rw [pow_succ']
  omega

private lemma three_pow_odd (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    omega

/-- Characterization of the trivial 1-circuit `(x = 1 ↔ a = 1 ∧ b = 1)`. -/
theorem steiner_trivial_iff {x a b : ℕ} (hc : IsOneCircuit x a b) :
    x = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro hx1
    rcases steiner_one_circuit_eq hc with ⟨hlt, h23, heq⟩
    rcases steiner_bounds hc with ⟨_, _, hba⟩
    rw [hx1, mul_one] at heq
    have ha1 : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by have := hc.ha; omega
      have h4a : 4 ∣ 2 ^ a := by
        have h : (2 ^ 2 : ℕ) ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha2
        simpa using h
      have h4ab : 4 ∣ 2 ^ (a + b) := by
        have h : (2 ^ 2 : ℕ) ∣ 2 ^ (a + b) := Nat.pow_dvd_pow 2 (by omega)
        simpa using h
      have hsum : 2 ^ (a + b) + 2 ^ a = 2 * 3 ^ a := by omega
      have hdvd : 4 ∣ 2 * 3 ^ a := by
        rw [← hsum]
        exact Nat.dvd_add h4ab h4a
      have h3odd := three_pow_odd a
      omega
    have hb1 : b = 1 := by have := hc.hb; omega
    exact ⟨ha1, hb1⟩
  · rintro ⟨rfl, rfl⟩
    rcases steiner_one_circuit_eq hc with ⟨_, _, heq⟩
    norm_num at heq
    exact heq

/-- Inner scan for the unique candidate `2 ^ (a + b) ∈ (3 ^ a, 2 * 3 ^ a)`,
jumping by `16 = 2 ^ 4` while safely below `3 ^ a` to keep kernel recursion shallow. -/
@[expose] def checkSteinerLoop (p3 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | r + 1, cur =>
    let cur16 := 16 * cur
    if cur16 ≤ p3 then
      checkSteinerLoop p3 p2 r cur16
    else
      let nxt := 2 * cur
      if p3 < nxt then
        if nxt < 2 * p3 then
          (p3 - p2) % (nxt - p3) != 0
        else
          true
      else
        checkSteinerLoop p3 p2 r nxt

/-- Boolean reflection checker ruling out non-trivial 1-circuits for a given `a`. -/
@[expose] def checkSteinerA (a : ℕ) : Bool :=
  if a ≤ 1 then true
  else checkSteinerLoop (3 ^ a) (2 ^ a) a (2 ^ a)

private lemma checkSteinerLoop_false (a : ℕ) :
    ∀ (rem k b : ℕ),
      k + 1 ≤ b →
      b ≤ k + rem →
      3 ^ a < 2 ^ (a + b) →
      2 ^ (a + b) < 2 * 3 ^ a →
      (3 ^ a - 2 ^ a) % (2 ^ (a + b) - 3 ^ a) = 0 →
      checkSteinerLoop (3 ^ a) (2 ^ a) rem (2 ^ (a + k)) = false := by
  intro rem
  induction rem with
  | zero =>
    intro k b hk hle
    omega
  | succ r ih =>
    intro k b hk hle hlow hhi hdiv
    simp only [checkSteinerLoop]
    have h16mul : 16 * 2 ^ (a + k) = 2 ^ (a + (k + 4)) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16, ← pow_add]
      congr 1
      omega
    by_cases h16le : 16 * 2 ^ (a + k) ≤ 3 ^ a
    · simp only [h16le, ↓reduceIte]
      rw [h16mul]
      have hk5 : k + 5 ≤ b := by
        by_contra hlt
        have hpow : 2 ^ (a + b) ≤ 2 ^ (a + (k + 4)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [← h16mul] at hpow
        omega
      exact ih (k + 4) b hk5 (by omega) hlow hhi hdiv
    · simp only [h16le, ↓reduceIte]
      have h2mul : 2 * 2 ^ (a + k) = 2 ^ (a + (k + 1)) := by
        rw [← pow_succ', add_assoc]
      rw [h2mul]
      by_cases hkb : b = k + 1
      · subst hkb
        simp [hlow, hhi, hdiv]
      · have hk2 : k + 2 ≤ b := by omega
        have hpow_le : 2 * 2 ^ (a + (k + 1)) ≤ 2 ^ (a + b) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hnot : ¬ (3 ^ a < 2 ^ (a + (k + 1))) := by omega
        simp only [hnot, ↓reduceIte]
        exact ih (k + 1) b hk2 (by omega) hlow hhi hdiv

/-- Binary divide-and-conquer interval checker stepping `(3 ^ a, 2 ^ a)` without `^` above 256. -/
@[expose] def checkSteinerTree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, len, _, _ => len == 0
  | fuel + 1, a, len, p3, p2 =>
    if len == 0 then true
    else if len == 1 then checkSteinerLoop p3 p2 a p2
    else
      let mid := len / 2
      checkSteinerTree fuel a mid p3 p2 &&
        checkSteinerTree fuel (a + mid) (len - mid) (p3 * 3 ^ mid) (p2 * 2 ^ mid)

private lemma checkSteinerTree_sound :
    ∀ (fuel a len : ℕ),
      checkSteinerTree fuel a len (3 ^ a) (2 ^ a) = true →
      ∀ k, a ≤ k → k < a + len →
        checkSteinerLoop (3 ^ k) (2 ^ k) k (2 ^ k) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro a len h k hk1 hk2
    simp only [checkSteinerTree, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro a len h k hk1 hk2
    by_cases h0 : len = 0
    · omega
    · by_cases h1 : len = 1
      · simp only [checkSteinerTree, beq_iff_eq, h1, ↓reduceIte] at h
        have hka : k = a := by omega
        rwa [hka]
      · simp only [checkSteinerTree, beq_iff_eq, h0, h1, ↓reduceIte, Bool.and_eq_true] at h
        have h3 : 3 ^ a * 3 ^ (len / 2) = 3 ^ (a + len / 2) := by rw [← pow_add]
        have h2 : 2 ^ a * 2 ^ (len / 2) = 2 ^ (a + len / 2) := by rw [← pow_add]
        rw [h3, h2] at h
        by_cases hlt : k < a + len / 2
        · exact ih a (len / 2) h.1 k hk1 hlt
        · exact ih (a + len / 2) (len - len / 2) h.2 k (by omega) (by omega)

/-- Soundness of `checkSteinerLoop` from
`checkSteinerLoop (3 ^ a) (2 ^ a) a (2 ^ a) = true`. -/
theorem steiner_no_circuit_of_loop {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hchk : checkSteinerLoop (3 ^ a) (2 ^ a) a (2 ^ a) = true) : False := by
  rcases steiner_one_circuit_eq hc with ⟨hlow, _, heq⟩
  rcases steiner_bounds hc with ⟨_, hhi, hba⟩
  have hdiv : (3 ^ a - 2 ^ a) % (2 ^ (a + b) - 3 ^ a) = 0 := by
    rw [← heq]
    exact Nat.mul_mod_right _ _
  have hfalse : checkSteinerLoop (3 ^ a) (2 ^ a) a (2 ^ a) = false := by
    simpa [Nat.add_zero] using
      checkSteinerLoop_false a a 0 b hc.hb (by omega) hlow hhi hdiv
  rw [hfalse] at hchk
  exact Bool.false_ne_true hchk

/-- Soundness of `checkSteinerA`: if `IsOneCircuit x a b` and `checkSteinerA a = true`,
then `(x, a, b) = (1, 1, 1)`. -/
theorem steiner_no_circuit_of_check {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hchk : checkSteinerA a = true) : x = 1 ∧ a = 1 ∧ b = 1 := by
  by_cases ha1 : a = 1
  · have hb1 : b = 1 := by
      have hba := (steiner_bounds hc).2.2
      have hb := hc.hb
      omega
    exact ⟨(steiner_trivial_iff hc).mpr ⟨ha1, hb1⟩, ha1, hb1⟩
  · have ha2 : 2 ≤ a := by have := hc.ha; omega
    have hnot : ¬ (a ≤ 1) := by omega
    simp only [checkSteinerA, hnot, ↓reduceIte] at hchk
    exact False.elim (steiner_no_circuit_of_loop hc hchk)

private lemma steiner_chk_tree :
    checkSteinerTree 10 2 499 (3 ^ 2) (2 ^ 2) = true := by
  rfl

/-- Steiner 1-circuit exclusion up to odd length `a ≤ 500`:
the only compressed Collatz 1-circuit with `a ≤ 500` is the trivial circuit `1 -> 2 -> 1`. -/
theorem steiner_no_nontrivial_1circuit_le_500 {x a b : ℕ}
    (hc : IsOneCircuit x a b) (hle : a ≤ 500) :
    x = 1 ∧ a = 1 ∧ b = 1 := by
  by_cases ha1 : a ≤ 1
  · have ha_eq : a = 1 := by have := hc.ha; omega
    have hb_eq : b = 1 := by
      have hba := (steiner_bounds hc).2.2
      have hb := hc.hb
      omega
    exact ⟨(steiner_trivial_iff hc).mpr ⟨ha_eq, hb_eq⟩, ha_eq, hb_eq⟩
  · have ha2 : 2 ≤ a := by omega
    have hchk : checkSteinerLoop (3 ^ a) (2 ^ a) a (2 ^ a) = true :=
      checkSteinerTree_sound 10 2 499 steiner_chk_tree a ha2 (by omega)
    exact False.elim (steiner_no_circuit_of_loop hc hchk)

end CollatzLab
