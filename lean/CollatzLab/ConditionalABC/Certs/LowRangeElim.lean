/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Core.CycleEquation
import Mathlib.Tactic.NormNum

/-!
# Pure Kernel Low-Range 1-Circuit Certificates (Zero `native_decide`)

This module provides computable, kernel-verified (`by decide`) low-range 1-circuit elimination
certificates for:
1. Standard Collatz `3x+1`: for all `x ≤ 1000`, the only 1-circuit is `x = 1` (`n = 1, b = 1`).
2. `5x+1`: for all `x ≤ 500`, the only 1-circuits are `x = 1` (`n = 2, b = 3`) and
   `x = 13` (`n = 3, b = 4`).
3. `3x+5`: for all `x ≤ 500`, the only 1-circuits are `x = 1` (`n = 1, b = 2`),
   `x = 5` (`n = 1, b = 1`), and `x = 19` (`n = 3, b = 2`).

All proofs use pure kernel reduction (`decide`) with **zero `native_decide`**, **zero `sorry`**,
and **zero custom axioms**.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Certs

open CollatzLab.ConditionalABC.Core

/-! ## 1. Fast Modular Exponentiation Helper -/

/-- Binary modular exponentiation `b ^ e % m`. -/
def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    if (e + 1) % 2 = 0 then
      let h := powMod b ((e + 1) / 2) m
      (h * h) % m
    else
      (b * powMod b e m) % m
termination_by e => e
decreasing_by
  · omega
  · omega

/-- Soundness of `powMod`: `powMod b e m = b ^ e % m`. -/
theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    cases e with
    | zero => simp [powMod]
    | succ k =>
      unfold powMod
      split_ifs with heven
      · have hdiv_lt : (k + 1) / 2 < k + 1 := by omega
        rw [ih ((k + 1) / 2) hdiv_lt]
        have hmul : (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
        have hpow : b ^ (k + 1) = b ^ ((k + 1) / 2) * b ^ ((k + 1) / 2) := by
          rw [← pow_add, hmul]
        rw [hpow, ← Nat.mul_mod]
      · rw [ih k (by omega), pow_succ', Nat.mul_mod_mod]

/-! ## 2. Exact First-Return 1-Circuit Checker -/

/-- Follow `qxCollatzT q d` through consecutive odd steps until the first even number, with
remaining fuel `fuel`. -/
def stripOdd (q d : ℕ) : ℕ → ℕ → Option ℕ
  | 0, y => if y % 2 = 0 then some y else none
  | fuel + 1, y => if y % 2 = 0 then some y else stripOdd q d fuel (qxCollatzT q d y)

/-- Follow `qxCollatzT q d` through consecutive even steps until the first odd number, with
remaining fuel `fuel`. -/
def stripEven (q d : ℕ) : ℕ → ℕ → Option ℕ
  | 0, y => if y % 2 = 1 then some y else none
  | fuel + 1, y => if y % 2 = 1 then some y else stripEven q d fuel (qxCollatzT q d y)

/-- Returns the first odd number reached after the initial odd run and even run starting at `x`. -/
def firstReturnOdd (q d fOdd fEven x : ℕ) : Option ℕ :=
  match stripOdd q d fOdd x with
  | none => none
  | some y => stripEven q d fEven y

private lemma stripOdd_of_run {q d n fuel x : ℕ} (hnf : n ≤ fuel)
    (hodd : ∀ j < n, ((qxCollatzT q d)^[j] x) % 2 = 1)
    (heven : ((qxCollatzT q d)^[n] x) % 2 = 0) :
    stripOdd q d fuel x = some ((qxCollatzT q d)^[n] x) := by
  induction n generalizing fuel x with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at heven
    cases fuel with
    | zero => simp [stripOdd, heven]
    | succ f => simp [stripOdd, heven]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hx_odd : x % 2 = 1 := by simpa using hodd 0 (by omega)
      simp only [stripOdd, hx_odd, one_ne_zero, ↓reduceIte]
      have hodd' : ∀ j < n, ((qxCollatzT q d)^[j] (qxCollatzT q d x)) % 2 = 1 := fun j hj => by
        simpa [Function.iterate_succ_apply] using hodd (j + 1) (by omega)
      have heven' : ((qxCollatzT q d)^[n] (qxCollatzT q d x)) % 2 = 0 := by
        simpa [Function.iterate_succ_apply] using heven
      simpa [Function.iterate_succ_apply] using ih (by omega) hodd' heven'

private lemma stripEven_of_run {q d b fuel y : ℕ} (hbf : b ≤ fuel)
    (heven : ∀ j < b, ((qxCollatzT q d)^[j] y) % 2 = 0)
    (hodd : ((qxCollatzT q d)^[b] y) % 2 = 1) :
    stripEven q d fuel y = some ((qxCollatzT q d)^[b] y) := by
  induction b generalizing fuel y with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hodd
    cases fuel with
    | zero => simp [stripEven, hodd]
    | succ f => simp [stripEven, hodd]
  | succ b ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hy_even : y % 2 = 0 := by simpa using heven 0 (by omega)
      simp only [stripEven, hy_even, zero_ne_one, ↓reduceIte]
      have heven' : ∀ j < b, ((qxCollatzT q d)^[j] (qxCollatzT q d y)) % 2 = 0 := fun j hj => by
        simpa [Function.iterate_succ_apply] using heven (j + 1) (by omega)
      have hodd' : ((qxCollatzT q d)^[b] (qxCollatzT q d y)) % 2 = 1 := by
        simpa [Function.iterate_succ_apply] using hodd
      simpa [Function.iterate_succ_apply] using ih (by omega) heven' hodd'

/-- Uniqueness of `b` for any `qx + d` 1-circuit with fixed `(q, d, x, n)`. -/
theorem qx_one_circuit_unique_b {q d x n b1 b2 : ℕ}
    (hc1 : IsQxOneCircuit q d x n b1) (hc2 : IsQxOneCircuit q d x n b2) :
    b1 = b2 := by
  have heq1 := (qx_one_circuit_eq hc1).2.2
  have heq2 := (qx_one_circuit_eq hc2).2.2
  have hqm2 : 0 < q - 2 := by have := hc1.hq3; omega
  have hsub : 2 ^ (n + b1) - q ^ n = 2 ^ (n + b2) - q ^ n :=
    Nat.eq_of_mul_eq_mul_left hqm2 (Nat.eq_of_mul_eq_mul_right hc1.hx (heq1.trans heq2.symm))
  have hlt1 := (qx_one_circuit_eq hc1).1
  have hlt2 := (qx_one_circuit_eq hc2).1
  have hpow : 2 ^ (n + b1) = 2 ^ (n + b2) := by omega
  have : n + b1 = n + b2 := Nat.pow_right_injective (by decide : 1 < 2) hpow
  omega

/-- Key soundness bridge: any `IsQxOneCircuit q d x n b` with `2 ^ n ≤ (q - 2) * x + d < 2 ^ fOdd`
and `b ≤ fEven` forces `firstReturnOdd q d fOdd fEven x = some x`. -/
theorem firstReturnOdd_of_isQxOneCircuit {q d x n b fOdd fEven : ℕ}
    (hc : IsQxOneCircuit q d x n b) (hnf : n ≤ fOdd) (hbf : b ≤ fEven) :
    firstReturnOdd q d fOdd fEven x = some x := by
  unfold firstReturnOdd
  have hy_even : ((qxCollatzT q d)^[n] x) % 2 = 0 := by
    simpa using hc.even_steps 0 hc.hb
  have hx_odd : ((qxCollatzT q d)^[b] ((qxCollatzT q d)^[n] x)) % 2 = 1 := by
    rw [hc.period]
    simpa using hc.odd_steps 0 hc.hn
  rw [stripOdd_of_run hnf hc.odd_steps hy_even]
  dsimp only
  rw [stripEven_of_run hbf hc.even_steps hx_odd, hc.period]

/-- Helper bounding `n ≤ fOdd` from `(q - 2) * x + d < 2 ^ (fOdd + 1)`. -/
theorem isQxOneCircuit_n_le_of_lt {q d x n b fOdd : ℕ}
    (hc : IsQxOneCircuit q d x n b) (hlt : (q - 2) * x + d < 2 ^ (fOdd + 1)) :
    n ≤ fOdd := by
  have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
  have hpos : 0 < (q - 2) * x + d := by have := hc.hd_odd; omega
  have hle : 2 ^ n ≤ (q - 2) * x + d := Nat.le_of_dvd hpos hdvd
  have hpow : 2 ^ n < 2 ^ (fOdd + 1) := lt_of_le_of_lt hle hlt
  by_contra hgt
  have : 2 ^ (fOdd + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Helper bounding `b ≤ fEven` from `(q - 2) * x + d` and `fOdd`:
since `2 ^ b * x = y ≤ q ^ n * ((q - 2) * x + d) / (2 ^ n * (q - 2)) ≤ q ^ fOdd * (x + d)`,
it suffices to have `q ^ fOdd * ((q - 2) * x + d) < 2 ^ (fEven + 1) * (q - 2)`. -/
theorem isQxOneCircuit_b_le_of_lt {q d x n b fOdd fEven : ℕ}
    (hc : IsQxOneCircuit q d x n b) (hnf : n ≤ fOdd)
    (hlt : q ^ fOdd * ((q - 2) * x + d) < 2 ^ (fEven + 1) * (q - 2) * x) :
    b ≤ fEven := by
  have hodd := qxCollatzT_odd_run hc.hq3 hc.hq_odd hc.hd_odd x n hc.odd_steps n le_rfl
  have heven := qxCollatzT_even_run q d ((qxCollatzT q d)^[n] x) b hc.even_steps b le_rfl
  rw [hc.period] at heven
  have h1 : 2 ^ b * (q - 2) * x ≤ 2 ^ n * ((q - 2) * (qxCollatzT q d)^[n] x + d) := by
    rw [← heven]
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    calc
      2 ^ b * (q - 2) * x = 1 * ((q - 2) * (2 ^ b * x)) := by ring
      _ ≤ 2 ^ n * ((q - 2) * (2 ^ b * x) + d) :=
        Nat.mul_le_mul h2n (Nat.le_add_right _ _)
  rw [hodd] at h1
  have h2 : q ^ n * ((q - 2) * x + d) ≤ q ^ fOdd * ((q - 2) * x + d) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hc.hq3; omega) hnf)
  have h3 : 2 ^ b * ((q - 2) * x) < 2 ^ (fEven + 1) * ((q - 2) * x) := by
    have hlt' : 2 ^ b * (q - 2) * x < 2 ^ (fEven + 1) * (q - 2) * x :=
      lt_of_le_of_lt (le_trans h1 h2) hlt
    linarith
  have hqm2x : 0 < (q - 2) * x := Nat.mul_pos (by have := hc.hq3; omega) hc.hx
  have hpow : 2 ^ b < 2 ^ (fEven + 1) := Nat.lt_of_mul_lt_mul_right h3
  by_contra hgt
  have : 2 ^ (fEven + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Boolean range check that every odd `x ∈ [lo, lo + len)` satisfying `firstReturnOdd = some x`
belongs to `allowed`. -/
def checkRangeAllowed (q d fOdd fEven : ℕ) (allowed : List ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let x := lo + k
    let ok := if x % 2 = 1 && firstReturnOdd q d fOdd fEven x == some x
      then allowed.contains x else true
    ok && checkRangeAllowed q d fOdd fEven allowed lo k

private theorem checkRangeAllowed_sound {q d fOdd fEven : ℕ} {allowed : List ℕ}
    {lo len x : ℕ} (hcheck : checkRangeAllowed q d fOdd fEven allowed lo len = true)
    (hlo : lo ≤ x) (hhi : x < lo + len) (hodd : x % 2 = 1)
    (hret : firstReturnOdd q d fOdd fEven x = some x) :
    x ∈ allowed := by
  induction len with
  | zero => omega
  | succ k ih =>
    unfold checkRangeAllowed at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases eq_or_lt_of_le (show x ≤ lo + k by omega) with rfl | hlt
    · have hok := hcheck.1
      simp only [hodd, hret, beq_self_eq_true, decide_true, and_self, ↓reduceIte,
        List.contains_iff_mem] at hok
      exact hok
    · exact ih hcheck.2 (by omega)

/-! ## 3. Kernel-Verified Range Checks (Chunked for Fast Pure `by decide`) -/

private theorem check_3x1_0 : checkRangeAllowed 3 1 9 15 [1] 1 200 = true := by decide
private theorem check_3x1_1 : checkRangeAllowed 3 1 9 15 [1] 201 200 = true := by decide
private theorem check_3x1_2 : checkRangeAllowed 3 1 9 15 [1] 401 200 = true := by decide
private theorem check_3x1_3 : checkRangeAllowed 3 1 9 15 [1] 601 200 = true := by decide
private theorem check_3x1_4 : checkRangeAllowed 3 1 9 15 [1] 801 200 = true := by decide

private theorem check_5x1_0 : checkRangeAllowed 5 1 10 23 [1, 13] 1 170 = true := by decide
private theorem check_5x1_1 : checkRangeAllowed 5 1 10 23 [1, 13] 171 170 = true := by decide
private theorem check_5x1_2 : checkRangeAllowed 5 1 10 23 [1, 13] 341 160 = true := by decide

private theorem check_3x5_0 : checkRangeAllowed 3 5 8 15 [1, 5, 19] 1 170 = true := by decide
private theorem check_3x5_1 : checkRangeAllowed 3 5 8 15 [1, 5, 19] 171 170 = true := by decide
private theorem check_3x5_2 : checkRangeAllowed 3 5 8 15 [1, 5, 19] 341 160 = true := by decide

/-! ## 4. Main Low-Range Classification Theorems -/

/-- Pure kernel certificate for `3x+1`: every 1-circuit with `x ≤ 1000` is the trivial `[1]`. -/
theorem collatz_one_circuit_no_nontrivial_le_1000 {x n b : ℕ}
    (hc : IsQxOneCircuit 3 1 x n b) (hx_le : x ≤ 1000) :
    x = 1 ∧ n = 1 ∧ b = 1 := by
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
  have hn_le : n ≤ 9 := isQxOneCircuit_n_le_of_lt hc (by omega : (3 - 2) * x + 1 < 2 ^ 10)
  have hlt_b : 3 ^ 9 * ((3 - 2) * x + 1) < 2 ^ 16 * (3 - 2) * x := by
    have := hc.hx; norm_num; omega
  have hb_le : b ≤ 15 := isQxOneCircuit_b_le_of_lt hc hn_le hlt_b
  have hret := firstReturnOdd_of_isQxOneCircuit hc hn_le hb_le
  have hmem : x ∈ ([1] : List ℕ) := by
    by_cases h0 : x < 201
    · exact checkRangeAllowed_sound check_3x1_0 hc.hx h0 hx_odd hret
    · by_cases h1 : x < 401
      · exact checkRangeAllowed_sound check_3x1_1 (by omega) h1 hx_odd hret
      · by_cases h2 : x < 601
        · exact checkRangeAllowed_sound check_3x1_2 (by omega) h2 hx_odd hret
        · by_cases h3 : x < 801
          · exact checkRangeAllowed_sound check_3x1_3 (by omega) h3 hx_odd hret
          · exact checkRangeAllowed_sound check_3x1_4 (by omega) (by omega) hx_odd hret
  have hx1 : x = 1 := by simpa using hmem
  subst hx1
  have hn1 : n = 1 := by
    have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
    have hle : 2 ^ n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hc.hn
    by_contra hne
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst hn1
  exact ⟨rfl, rfl, qx_one_circuit_unique_b hc collatz_trivial_one_circuit⟩

/-- Pure kernel certificate for `5x+1`: every 1-circuit with `x ≤ 500` is either
`[1, 3]` (`x = 1, n = 2, b = 3`) or `[13, 33, 83]` (`x = 13, n = 3, b = 4`). -/
theorem five_x_plus_one_one_circuit_exact_le_500 {x n b : ℕ}
    (hc : IsQxOneCircuit 5 1 x n b) (hx_le : x ≤ 500) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨ (x = 13 ∧ n = 3 ∧ b = 4) := by
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
  have hn_le : n ≤ 10 := isQxOneCircuit_n_le_of_lt hc (by omega : (5 - 2) * x + 1 < 2 ^ 11)
  have hlt_b : 5 ^ 10 * ((5 - 2) * x + 1) < 2 ^ 24 * (5 - 2) * x := by
    have := hc.hx; norm_num; omega
  have hb_le : b ≤ 23 := isQxOneCircuit_b_le_of_lt hc hn_le hlt_b
  have hret := firstReturnOdd_of_isQxOneCircuit hc hn_le hb_le
  have hmem : x ∈ ([1, 13] : List ℕ) := by
    by_cases h0 : x < 171
    · exact checkRangeAllowed_sound check_5x1_0 hc.hx h0 hx_odd hret
    · by_cases h1 : x < 341
      · exact checkRangeAllowed_sound check_5x1_1 (by omega) h1 hx_odd hret
      · exact checkRangeAllowed_sound check_5x1_2 (by omega) (by omega) hx_odd hret
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · left
    have hn2 : n = 2 := by
      have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
      have hle : 2 ^ n ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hn_lt : n ≤ 2 := by
        by_contra hgt
        have : 8 ≤ 2 ^ n := le_trans (by decide : 8 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hn_ne1 : n ≠ 1 := by
        intro h1; subst h1
        have h1odd : ((qxCollatzT 5 1)^[1] 1) % 2 = 0 := by simpa using hc.even_steps 0 hc.hb
        have : ((qxCollatzT 5 1)^[1] 1) % 2 = 1 := by decide
        omega
      have := hc.hn; omega
    subst hn2
    exact ⟨rfl, rfl, qx_one_circuit_unique_b hc five_x_plus_one_one_circuit_1⟩
  · right
    have hn3 : n = 3 := by
      have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
      have hle : 2 ^ n ≤ 40 := Nat.le_of_dvd (by decide) hdvd
      have hn_lt : n ≤ 5 := by
        by_contra hgt
        have : 64 ≤ 2 ^ n := le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hn_ne : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 5 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; subst h
          have he : ((qxCollatzT 5 1)^[1] 13) % 2 = 0 := by simpa using hc.even_steps 0 hc.hb
          have : ((qxCollatzT 5 1)^[1] 13) % 2 = 1 := by decide
          omega
        · intro h; subst h
          have he : ((qxCollatzT 5 1)^[2] 13) % 2 = 0 := by simpa using hc.even_steps 0 hc.hb
          have : ((qxCollatzT 5 1)^[2] 13) % 2 = 1 := by decide
          omega
        · intro h; subst h
          have ho : ((qxCollatzT 5 1)^[3] 13) % 2 = 1 := hc.odd_steps 3 (by omega)
          have : ((qxCollatzT 5 1)^[3] 13) % 2 = 0 := by decide
          omega
        · intro h; subst h
          have ho : ((qxCollatzT 5 1)^[3] 13) % 2 = 1 := hc.odd_steps 3 (by omega)
          have : ((qxCollatzT 5 1)^[3] 13) % 2 = 0 := by decide
          omega
      have := hc.hn; omega
    subst hn3
    exact ⟨rfl, rfl, qx_one_circuit_unique_b hc five_x_plus_one_one_circuit_13⟩

/-- Pure kernel certificate for `3x+5`: every 1-circuit with `x ≤ 500` is one of
`x = 1` (`n = 1, b = 2`), `x = 5` (`n = 1, b = 1`), or `x = 19` (`n = 3, b = 2`). -/
theorem three_x_plus_five_one_circuit_exact_le_500 {x n b : ℕ}
    (hc : IsQxOneCircuit 3 5 x n b) (hx_le : x ≤ 500) :
    (x = 1 ∧ n = 1 ∧ b = 2) ∨ (x = 5 ∧ n = 1 ∧ b = 1) ∨ (x = 19 ∧ n = 3 ∧ b = 2) := by
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
  have hn_le : n ≤ 8 := isQxOneCircuit_n_le_of_lt hc (by omega : (3 - 2) * x + 5 < 2 ^ 9)
  have hlt_b : 3 ^ 8 * ((3 - 2) * x + 5) < 2 ^ 16 * (3 - 2) * x := by
    have := hc.hx; norm_num; omega
  have hb_le : b ≤ 15 := isQxOneCircuit_b_le_of_lt hc hn_le hlt_b
  have hret := firstReturnOdd_of_isQxOneCircuit hc hn_le hb_le
  have hmem : x ∈ ([1, 5, 19] : List ℕ) := by
    by_cases h0 : x < 171
    · exact checkRangeAllowed_sound check_3x5_0 hc.hx h0 hx_odd hret
    · by_cases h1 : x < 341
      · exact checkRangeAllowed_sound check_3x5_1 (by omega) h1 hx_odd hret
      · exact checkRangeAllowed_sound check_3x5_2 (by omega) (by omega) hx_odd hret
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · left
    have hn1 : n = 1 := by
      have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
      have hle : 2 ^ n ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hn_lt : n ≤ 2 := by
        by_contra hgt
        have : 8 ≤ 2 ^ n := le_trans (by decide : 8 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hn_ne2 : n ≠ 2 := by
        intro h; subst h
        have ho : ((qxCollatzT 3 5)^[1] 1) % 2 = 1 := hc.odd_steps 1 (by decide)
        have : ((qxCollatzT 3 5)^[1] 1) % 2 = 0 := by decide
        omega
      have := hc.hn; omega
    subst hn1
    exact ⟨rfl, rfl, qx_one_circuit_unique_b hc three_x_plus_five_one_circuit_1⟩
  · right; left
    have hn1 : n = 1 := by
      have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
      have hle : 2 ^ n ≤ 10 := Nat.le_of_dvd (by decide) hdvd
      have hn_lt : n ≤ 3 := by
        by_contra hgt
        have : 16 ≤ 2 ^ n := le_trans (by decide : 16 ≤ 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hn_ne : n ≠ 2 ∧ n ≠ 3 := by
        refine ⟨?_, ?_⟩
        · intro h; subst h
          have ho : ((qxCollatzT 3 5)^[1] 5) % 2 = 1 := hc.odd_steps 1 (by omega)
          have : ((qxCollatzT 3 5)^[1] 5) % 2 = 0 := by decide
          omega
        · intro h; subst h
          have ho : ((qxCollatzT 3 5)^[1] 5) % 2 = 1 := hc.odd_steps 1 (by omega)
          have : ((qxCollatzT 3 5)^[1] 5) % 2 = 0 := by decide
          omega
      have := hc.hn; omega
    subst hn1
    exact ⟨rfl, rfl, qx_one_circuit_unique_b hc three_x_plus_five_one_circuit_5⟩
  · right; right
    have hn3 : n = 3 := by
      have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
      have hle : 2 ^ n ≤ 24 := Nat.le_of_dvd (by decide) hdvd
      have hn_lt : n ≤ 4 := by
        by_contra hgt
        have : 32 ≤ 2 ^ n := le_trans (by decide : 32 ≤ 2 ^ 5)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hn_ne : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; subst h
          have he : ((qxCollatzT 3 5)^[1] 19) % 2 = 0 := by simpa using hc.even_steps 0 hc.hb
          have : ((qxCollatzT 3 5)^[1] 19) % 2 = 1 := by decide
          omega
        · intro h; subst h
          have he : ((qxCollatzT 3 5)^[2] 19) % 2 = 0 := by simpa using hc.even_steps 0 hc.hb
          have : ((qxCollatzT 3 5)^[2] 19) % 2 = 1 := by decide
          omega
        · intro h; subst h
          have ho : ((qxCollatzT 3 5)^[3] 19) % 2 = 1 := hc.odd_steps 3 (by omega)
          have : ((qxCollatzT 3 5)^[3] 19) % 2 = 0 := by decide
          omega
      have := hc.hn; omega
    subst hn3
    exact ⟨rfl, rfl, qx_one_circuit_unique_b hc three_x_plus_five_one_circuit_19⟩

end CollatzLab.ConditionalABC.Certs
