/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.BakerCycleElim
import all CollatzLab.Basic
import all CollatzLab.SimonsDeWeger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized `3x+d` Cycles and `(2m+2)`-Term `{2,3}`-Unit Identities

This module develops the exact algebraic and arithmetic structure of compressed generalized
Collatz maps `genCollatzT d n = if n % 2 = 0 then n / 2 else (3 * n + d) / 2` for odd `d ≥ 1`:
1. Exact odd-run and even-run affine invariants (`genCollatzT_odd_run`, `genCollatzT_odd_run_dvd`,
   `genCollatzT_even_run`).
2. Generalized `1`-circuits (`IsGenOneCircuit d x n b`), non-vacuity witnesses for `3x+5`
   (`x = 1` and `x = 19`), the 2-adic `q`-reduction
   `(2 ^ (n + b) - 3 ^ n) * q = d * (2 ^ b - 1)`, the exponential bracket
   `2 ^ (5 * b) < (1 + d) ^ 5 * 2 ^ (3 * n)`, and non-degeneracy of all three 2-term subsums.
3. Generalized `m`-cycles (`IsGenMCycle d m x r s`), the exact `(2m+2)`-term integer zero-sum
   tuple `genMCycleTuple` with `gcd ∣ d` and every term supported on primes dividing `6*d*x₀`,
   the Baker-free valley bound `xmin < m * d * 2 ^ L`, and the Baker-combined polynomial bound
   `xmin < m * d * K ^ D / C_B`.
-/

public section

namespace CollatzLab

/-! ## 1. Generalized Compressed `3x+d` Map and Run Invariants -/

/-- Compressed generalized Collatz map `T_d(n) = n / 2` if even, `(3 * n + d) / 2` if odd. -/
@[expose] def genCollatzT (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

lemma genCollatzT_even (d n : ℕ) : genCollatzT d (2 * n) = n := by
  simp [genCollatzT]

lemma genCollatzT_odd {d n : ℕ} (hd : d % 2 = 1) (hn : n % 2 = 1) :
    2 * genCollatzT d n = 3 * n + d := by
  simp [genCollatzT, hn]
  omega

/-- For `d = 1`, `genCollatzT 1` agrees identically with `collatzT`. -/
lemma genCollatzT_one_eq : genCollatzT 1 = collatzT := by
  funext n
  by_cases hn : n % 2 = 0
  · simp [genCollatzT, collatzT, hn]
  · simp [genCollatzT, collatzT, hn]

/-- Exact affine invariant along `a` consecutive odd steps of `genCollatzT d` (odd `d`). -/
theorem genCollatzT_odd_run {d : ℕ} (hd : d % 2 = 1) (x a : ℕ)
    (hodd : ∀ j < a, ((genCollatzT d)^[j] x) % 2 = 1) :
    ∀ j ≤ a, 2 ^ j * ((genCollatzT d)^[j] x + d) = 3 ^ j * (x + d) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : ((genCollatzT d)^[j] x) % 2 = 1 := hodd j (by omega)
    have hstep : 2 * (genCollatzT d ((genCollatzT d)^[j] x) + d) =
        3 * ((genCollatzT d)^[j] x + d) := by
      have ho := genCollatzT_odd hd hm
      omega
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep, mul_left_comm,
      ih (by omega), ← mul_assoc, ← pow_succ']

/-- Along `a` consecutive odd steps of `genCollatzT d` (odd `d`), `2 ^ a ∣ (x + d)`. -/
theorem genCollatzT_odd_run_dvd {d : ℕ} (hd : d % 2 = 1) {x a : ℕ}
    (hodd : ∀ j < a, ((genCollatzT d)^[j] x) % 2 = 1) :
    2 ^ a ∣ (x + d) := by
  have heq := genCollatzT_odd_run hd x a hodd a (le_refl a)
  have hdvd : 2 ^ a ∣ 3 ^ a * (x + d) := ⟨(genCollatzT d)^[a] x + d, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) := (by decide : Nat.Coprime 2 3).pow a a
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact scaling invariant along `b` consecutive even steps of `genCollatzT d`. -/
theorem genCollatzT_even_run (d y b : ℕ)
    (heven : ∀ j < b, ((genCollatzT d)^[j] y) % 2 = 0) :
    ∀ j ≤ b, 2 ^ j * (genCollatzT d)^[j] y = y := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := heven j (by omega)
    have hq : (genCollatzT d)^[j] y = 2 * ((genCollatzT d)^[j] y / 2) := by omega
    have hstep : 2 * genCollatzT d ((genCollatzT d)^[j] y) = (genCollatzT d)^[j] y := by
      rw [hq, genCollatzT_even]
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
    exact ih (by omega)

/-! ## 2. Generalized `3x+d` 1-Circuits and 2-Adic `q`-Reduction -/

/-- A compressed generalized `3x+d` 1-circuit `(x, n, b)` with odd `d ≥ 1`. -/
structure IsGenOneCircuit (d x n b : ℕ) : Prop where
  hd : d % 2 = 1
  hx : 1 ≤ x
  hn : 1 ≤ n
  hb : 1 ≤ b
  odd_steps : ∀ j < n, ((genCollatzT d)^[j] x) % 2 = 1
  even_steps : ∀ j < b, ((genCollatzT d)^[j] ((genCollatzT d)^[n] x)) % 2 = 0
  period : (genCollatzT d)^[b] ((genCollatzT d)^[n] x) = x

/-- For `d = 1`, `IsGenOneCircuit 1` is equivalent to `IsOneCircuit`. -/
theorem isGenOneCircuit_one_iff {x a b : ℕ} :
    IsGenOneCircuit 1 x a b ↔ IsOneCircuit x a b := by
  constructor
  · intro h
    refine ⟨h.hx, h.hn, h.hb, ?_, ?_, ?_⟩
    · simpa [genCollatzT_one_eq] using h.odd_steps
    · simpa [genCollatzT_one_eq] using h.even_steps
    · simpa [genCollatzT_one_eq] using h.period
  · intro h
    refine ⟨by decide, h.hx, h.ha, h.hb, ?_, ?_, ?_⟩
    · simpa [genCollatzT_one_eq] using h.odd_steps
    · simpa [genCollatzT_one_eq] using h.even_steps
    · simpa [genCollatzT_one_eq] using h.period

/-- Non-vacuity witness: the `3x+5` 1-circuit `1 → 4 → 2 → 1` (`n = 1, b = 2`). -/
theorem gen_one_circuit_d5_x1 : IsGenOneCircuit 5 1 1 2 where
  hd := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps := by
    intro j hj
    have : j = 0 := by omega
    subst this; decide
  even_steps := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  period := by decide

/-- Non-vacuity witness: `3x+5` 1-circuit `19 → 31 → 49 → 76 → 38 → 19` (`n=3, b=2`). -/
theorem gen_one_circuit_d5_x19 : IsGenOneCircuit 5 19 3 2 where
  hd := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  even_steps := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  period := by decide

/-- Exact generalized Steiner equation `(2^(n+b) - 3^n) * x = d * (3^n - 2^n)`. -/
theorem gen_one_circuit_eq {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    3 ^ n < 2 ^ (n + b) ∧ 2 ^ n ≤ 3 ^ n ∧
      (2 ^ (n + b) - 3 ^ n) * x = d * (3 ^ n - 2 ^ n) := by
  have hodd := genCollatzT_odd_run hc.hd x n hc.odd_steps n (le_refl n)
  have heven := genCollatzT_even_run d ((genCollatzT d)^[n] x) b hc.even_steps b (le_refl b)
  rw [hc.period] at heven
  have hcomb : 2 ^ (n + b) * x + d * 2 ^ n = 3 ^ n * x + d * 3 ^ n := by
    have h1 : 2 ^ n * ((genCollatzT d)^[n] x + d) = 2 ^ (n + b) * x + d * 2 ^ n := by
      calc
        2 ^ n * ((genCollatzT d)^[n] x + d) = 2 ^ n * (2 ^ b * x + d) := by rw [heven]
        _ = 2 ^ (n + b) * x + d * 2 ^ n := by rw [pow_add]; ring
    have h2 : 3 ^ n * (x + d) = 3 ^ n * x + d * 3 ^ n := by ring
    rw [← h1, hodd, h2]
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have h23 : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by omega) (by have := hc.hn; omega)
  have hd23 : d * 2 ^ n < d * 3 ^ n := Nat.mul_lt_mul_of_pos_left h23 hd_pos
  have hlt : 3 ^ n < 2 ^ (n + b) := by
    by_contra hle
    have hmul : 2 ^ (n + b) * x ≤ 3 ^ n * x := Nat.mul_le_mul_right x (Nat.le_of_not_lt hle)
    omega
  refine ⟨hlt, Nat.le_of_lt h23, ?_⟩
  rw [Nat.sub_mul, Nat.mul_sub]
  have h3le : 3 ^ n * x ≤ 2 ^ (n + b) * x := Nat.mul_le_mul_right x (Nat.le_of_lt hlt)
  omega

/-- Key 2-adic `q`-reduction for generalized `3x+d` 1-circuits:
writing `x + d = 2 ^ n * q` eliminates `x` and `3 ^ n` on the RHS to yield
`(2 ^ (n + b) - 3 ^ n) * q = d * (2 ^ b - 1)`. -/
theorem gen_one_circuit_q_eq {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    ∃ q : ℕ, 1 ≤ q ∧ x + d = 2 ^ n * q ∧
      (2 ^ (n + b) - 3 ^ n) * q = d * (2 ^ b - 1) := by
  have hdvd : 2 ^ n ∣ x + d := genCollatzT_odd_run_dvd hc.hd hc.odd_steps
  rcases hdvd with ⟨q, hq_eq⟩
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq_eq
    have := hc.hx
    omega
  refine ⟨q, hq_pos, hq_eq, ?_⟩
  rcases gen_one_circuit_eq hc with ⟨hlt, h23, heq⟩
  have hmul : 2 ^ n * ((2 ^ (n + b) - 3 ^ n) * q) = 2 ^ n * (d * (2 ^ b - 1)) := by
    have h_lhs : 2 ^ n * ((2 ^ (n + b) - 3 ^ n) * q) = (2 ^ (n + b) - 3 ^ n) * (x + d) := by
      rw [hq_eq]; ring
    rw [h_lhs, mul_add, heq]
    have h1 : d * (3 ^ n - 2 ^ n) + (2 ^ (n + b) - 3 ^ n) * d = d * (2 ^ (n + b) - 2 ^ n) := by
      have h3le : 3 ^ n ≤ 2 ^ (n + b) := Nat.le_of_lt hlt
      zify [h23, h3le, le_trans h23 h3le]
      ring
    rw [h1]
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have h2 : 2 ^ n * (2 ^ b - 1) = 2 ^ (n + b) - 2 ^ n := by
      zify [h2b, le_trans h23 (Nat.le_of_lt hlt)]
      rw [pow_add]
      ring
    rw [← h2]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n) hmul

/-- Upper exponential ratio for any generalized `3x+d` 1-circuit:
`2 ^ (n + b) < (1 + d) * 3 ^ n`. -/
theorem gen_one_circuit_upper_ratio {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    2 ^ (n + b) < (1 + d) * 3 ^ n := by
  rcases gen_one_circuit_eq hc with ⟨hlt, h23, heq⟩
  have hmul : 2 ^ (n + b) - 3 ^ n ≤ d * (3 ^ n - 2 ^ n) := by
    calc
      2 ^ (n + b) - 3 ^ n = (2 ^ (n + b) - 3 ^ n) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ (n + b) - 3 ^ n) * x := Nat.mul_le_mul_left _ hc.hx
      _ = d * (3 ^ n - 2 ^ n) := heq
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have h2n_pos : 0 < 2 ^ n := by positivity
  have hd2n_pos : 0 < d * 2 ^ n := Nat.mul_pos hd_pos h2n_pos
  have h3sub : d * (3 ^ n - 2 ^ n) < d * 3 ^ n := by
    rw [Nat.mul_sub]
    have : d * 2 ^ n ≤ d * 3 ^ n := Nat.mul_le_mul_left d h23
    omega
  rw [add_mul, one_mul]
  omega

/-- Pure `b`-vs-`n` exponential bound via `3 ^ 5 = 243 < 256 = 2 ^ 8`:
`2 ^ (5 * b) < (1 + d) ^ 5 * 2 ^ (3 * n)`. -/
theorem gen_one_circuit_five_b_bound {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    2 ^ (5 * b) < (1 + d) ^ 5 * 2 ^ (3 * n) := by
  have hup := gen_one_circuit_upper_ratio hc
  have h5 : (2 ^ (n + b)) ^ 5 < ((1 + d) * 3 ^ n) ^ 5 :=
    Nat.pow_lt_pow_left hup (by decide)
  have h35 : 3 ^ (5 * n) ≤ 2 ^ (8 * n) := by
    have h1 : (3 ^ 5) ^ n ≤ (2 ^ 8) ^ n := Nat.pow_le_pow_left (by norm_num : 3 ^ 5 ≤ 2 ^ 8) n
    rw [← pow_mul, ← pow_mul] at h1
    exact h1
  have hlhs : (2 ^ (n + b)) ^ 5 = 2 ^ (5 * n) * 2 ^ (5 * b) := by
    rw [← pow_mul, ← pow_add]
    congr 1; ring
  have hrhs : ((1 + d) * 3 ^ n) ^ 5 = (1 + d) ^ 5 * 3 ^ (5 * n) := by
    rw [mul_pow, ← pow_mul]
    congr 2; ring
  rw [hlhs, hrhs] at h5
  have hle : (1 + d) ^ 5 * 3 ^ (5 * n) ≤ (1 + d) ^ 5 * (2 ^ (5 * n) * 2 ^ (3 * n)) := by
    calc
      (1 + d) ^ 5 * 3 ^ (5 * n) ≤ (1 + d) ^ 5 * 2 ^ (8 * n) := Nat.mul_le_mul_left _ h35
      _ = (1 + d) ^ 5 * (2 ^ (5 * n) * 2 ^ (3 * n)) := by
        rw [← pow_add]; congr 2; ring
  have hcomb : 2 ^ (5 * n) * 2 ^ (5 * b) < 2 ^ (5 * n) * ((1 + d) ^ 5 * 2 ^ (3 * n)) := by
    have := lt_of_lt_of_le h5 hle
    linarith
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- Elementary upper bound `x < d * 3 ^ n` for any generalized `3x+d` 1-circuit. -/
theorem gen_one_circuit_x_lt {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    x < d * 3 ^ n := by
  rcases gen_one_circuit_eq hc with ⟨hlt, h23, heq⟩
  have hdiff : 1 ≤ 2 ^ (n + b) - 3 ^ n := by omega
  have hx_le : x ≤ d * (3 ^ n - 2 ^ n) := by
    calc
      x = 1 * x := (Nat.one_mul x).symm
      _ ≤ (2 ^ (n + b) - 3 ^ n) * x := Nat.mul_le_mul_right x hdiff
      _ = d * (3 ^ n - 2 ^ n) := heq
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have h2n_pos : 0 < 2 ^ n := by positivity
  have hd2n_pos : 0 < d * 2 ^ n := Nat.mul_pos hd_pos h2n_pos
  have hlt_rhs : d * (3 ^ n - 2 ^ n) < d * 3 ^ n := by
    rw [Nat.mul_sub]
    have : d * 2 ^ n ≤ d * 3 ^ n := Nat.mul_le_mul_left d h23
    omega
  exact lt_of_le_of_lt hx_le hlt_rhs

/-- Non-degeneracy of the 4-term `3x+d` 1-circuit tuple
`(2^(n+b)*x, -3^n*x, -d*3^n, d*2^n)`: all three 2-term subsums involving `a₀` are nonzero,
excluding all degree-1 vanishing-subsum curves of `MinimalFourTermException`. -/
theorem gen_one_circuit_four_term_nondegenerate {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    let a0 : ℤ := (2 ^ (n + b) * x : ℕ)
    let a1 : ℤ := -((3 ^ n * x : ℕ) : ℤ)
    let a2 : ℤ := -((d * 3 ^ n : ℕ) : ℤ)
    let a3 : ℤ := (d * 2 ^ n : ℕ)
    a0 + a1 + a2 + a3 = 0 ∧ a0 + a1 ≠ 0 ∧ a0 + a2 ≠ 0 ∧ a0 + a3 ≠ 0 := by
  rcases gen_one_circuit_eq hc with ⟨hlt, h23, heq⟩
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hsum : (2 ^ (n + b) * x : ℤ) + -((3 ^ n * x : ℕ) : ℤ) +
      -((d * 3 ^ n : ℕ) : ℤ) + (d * 2 ^ n : ℕ) = 0 := by
    have h3le : 3 ^ n ≤ 2 ^ (n + b) := Nat.le_of_lt hlt
    have hz : ((2 ^ (n + b) - 3 ^ n) * x : ℕ) = d * (3 ^ n - 2 ^ n) := heq
    have hzZ : (((2 ^ (n + b) - 3 ^ n) * x : ℕ) : ℤ) = ((d * (3 ^ n - 2 ^ n) : ℕ) : ℤ) := by
      exact_mod_cast hz
    rw [Nat.cast_mul, Nat.cast_sub h3le, Nat.cast_mul, Nat.cast_sub h23] at hzZ
    push_cast at hzZ ⊢
    linarith
  have hs1 : (2 ^ (n + b) * x : ℤ) + -((3 ^ n * x : ℕ) : ℤ) ≠ 0 := by
    have hlt' : 3 ^ n * x < 2 ^ (n + b) * x := Nat.mul_lt_mul_of_pos_right hlt hc.hx
    have hltZ : ((3 ^ n * x : ℕ) : ℤ) < ((2 ^ (n + b) * x : ℕ) : ℤ) := by
      exact_mod_cast hlt'
    push_cast at hltZ ⊢
    linarith
  have hs2 : (2 ^ (n + b) * x : ℤ) + -((d * 3 ^ n : ℕ) : ℤ) ≠ 0 := by
    intro h0
    have hEqZ : ((3 ^ n * x : ℕ) : ℤ) = ((d * 2 ^ n : ℕ) : ℤ) := by
      push_cast at hsum h0 ⊢; linarith
    have hEqN : 3 ^ n * x = d * 2 ^ n := by exact_mod_cast hEqZ
    have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
    have h3_odd_aux : ∀ t : ℕ, 3 ^ t % 2 = 1 := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h3_odd : 3 ^ n % 2 = 1 := h3_odd_aux n
    have h2_pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by have := hc.hn; omega)
    have h2_dvd : 2 ∣ d * 2 ^ n := dvd_mul_of_dvd_right h2_pow d
    rw [← hEqN] at h2_dvd
    have : (3 ^ n * x) % 2 = 1 := by rw [Nat.mul_mod, h3_odd, hx_odd]
    omega
  have hs3 : (2 ^ (n + b) * x : ℤ) + (d * 2 ^ n : ℕ) ≠ 0 := by
    have h1 : (0 : ℤ) < ((2 ^ (n + b) * x : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos (by positivity : 0 < 2 ^ (n + b)) hc.hx
    have h2 : (0 : ℤ) ≤ ((d * 2 ^ n : ℕ) : ℤ) := by positivity
    push_cast at h1 h2 ⊢
    linarith
  exact ⟨hsum, hs1, hs2, hs3⟩

/-! ## 3. Generalized `3x+d` `m`-Cycles and `(2m+2)`-Term Zero-Sum Identity -/

/-- A compressed generalized `3x+d` `m`-cycle with odd `d ≥ 1`. -/
structure IsGenMCycle (d m : ℕ) (x r s : Fin m → ℕ) : Prop where
  hd : d % 2 = 1
  hm : 1 ≤ m
  hx : ∀ i, 1 ≤ x i
  hr : ∀ i, 1 ≤ r i
  hs : ∀ i, 1 ≤ s i
  odd_steps : ∀ i, ∀ j < r i, ((genCollatzT d)^[j] (x i)) % 2 = 1
  even_steps : ∀ i, ∀ j < s i, ((genCollatzT d)^[j] ((genCollatzT d)^[r i] (x i))) % 2 = 0
  transition : ∀ i : Fin m,
    (genCollatzT d)^[s i] ((genCollatzT d)^[r i] (x i)) =
      x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- For `d = 1`, `IsGenMCycle 1` is equivalent to `IsMCycle`. -/
theorem isGenMCycle_one_iff {m : ℕ} {x r s : Fin m → ℕ} :
    IsGenMCycle 1 m x r s ↔ IsMCycle m x r s := by
  constructor
  · intro h
    refine ⟨h.hm, h.hx, h.hr, h.hs, ?_, ?_, ?_⟩
    · simpa [genCollatzT_one_eq] using h.odd_steps
    · simpa [genCollatzT_one_eq] using h.even_steps
    · simpa [genCollatzT_one_eq] using h.transition
  · intro h
    refine ⟨by decide, h.hm, h.hx, h.hr, h.hs, ?_, ?_, ?_⟩
    · simpa [genCollatzT_one_eq] using h.odd_steps
    · simpa [genCollatzT_one_eq] using h.even_steps
    · simpa [genCollatzT_one_eq] using h.transition

/-- Embed a generalized `1`-circuit as a generalized `1`-cycle (`m = 1`). -/
theorem isGenMCycle_of_oneCircuit {d x n b : ℕ} (hc : IsGenOneCircuit d x n b) :
    IsGenMCycle d 1 (fun _ => x) (fun _ => n) (fun _ => b) where
  hd := hc.hd
  hm := le_refl 1
  hx _ := hc.hx
  hr _ := hc.hn
  hs _ := hc.hb
  odd_steps _ := hc.odd_steps
  even_steps _ := hc.even_steps
  transition _ := hc.period

/-- Exact block affine equation for a generalized `3x+d` `m`-cycle. -/
theorem gen_mcycle_block_eq {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin m) :
    2 ^ (r i + s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ + d * 2 ^ (r i) =
      3 ^ (r i) * x i + d * 3 ^ (r i) := by
  have hodd := genCollatzT_odd_run hc.hd (x i) (r i) (hc.odd_steps i) (r i) (le_refl _)
  have heven := genCollatzT_even_run d ((genCollatzT d)^[r i] (x i)) (s i)
    (hc.even_steps i) (s i) (le_refl _)
  rw [hc.transition i] at heven
  calc
    2 ^ (r i + s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ + d * 2 ^ (r i)
      = 2 ^ (r i) * (2 ^ (s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ + d) := by
          rw [pow_add]; ring
    _ = 2 ^ (r i) * ((genCollatzT d)^[r i] (x i) + d) := by rw [heven]
    _ = 3 ^ (r i) * (x i + d) := hodd
    _ = 3 ^ (r i) * x i + d * 3 ^ (r i) := by ring

/-- Suffix sum of odd run lengths strictly after block `j`. -/
@[expose] def genMCycleA {m : ℕ} (r : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => j.val < t.val), r t

/-- Prefix sum of total block lengths strictly before block `j`. -/
@[expose] def genMCycleB {m : ℕ} (r s : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < j.val), (r t + s t)

/-- The `(2m + 2)`-term `{2, 3}`-unit integer tuple associated to a generalized `m`-cycle:
`a₀ = 2^L * x₀`, `a₁ = -3^K * x₀`,
`a_{2+j} = -d * 3^{A_j + r_j} * 2^{B_j}`,
`a_{2+m+j} = d * 3^{A_j} * 2^{B_j + r_j}`. -/
@[expose] def genMCycleTuple (d m : ℕ) (hm : 0 < m) (x r s : Fin m → ℕ)
    (i : Fin (2 * m + 2)) : ℤ :=
  if i.val = 0 then
    (2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℕ)
  else if i.val = 1 then
    -((3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℕ) : ℤ)
  else if h1 : i.val < 2 + m then
    -((d * 3 ^ (genMCycleA r ⟨i.val - 2, by omega⟩ + r ⟨i.val - 2, by omega⟩) *
      2 ^ (genMCycleB r s ⟨i.val - 2, by omega⟩) : ℕ) : ℤ)
  else
    ((d * 3 ^ (genMCycleA r ⟨i.val - 2 - m, by omega⟩) *
      2 ^ (genMCycleB r s ⟨i.val - 2 - m, by omega⟩ +
        r ⟨i.val - 2 - m, by omega⟩) : ℕ) : ℤ)

/-- Partial suffix odd-step sum for `k ≤ m`. -/
private def suffOdd {m : ℕ} (r : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => k ≤ t.val), r t

/-- Partial prefix length sum for `k ≤ m`. -/
private def prefLen {m : ℕ} (r s : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < k), (r t + s t)

private lemma suffOdd_zero {m : ℕ} (r : Fin m → ℕ) : suffOdd r 0 = mCycleOddSteps r := by
  simp [suffOdd, mCycleOddSteps]

private lemma suffOdd_self {m : ℕ} (r : Fin m → ℕ) : suffOdd r m = 0 := by
  have hempty : (Finset.univ.filter (fun t : Fin m => m ≤ t.val)) = ∅ := by
    ext t; simp
  simp [suffOdd, hempty]

private lemma prefLen_zero {m : ℕ} (r s : Fin m → ℕ) : prefLen r s 0 = 0 := by
  simp [prefLen]

private lemma prefLen_self {m : ℕ} (r s : Fin m → ℕ) : prefLen r s m = mCycleLen r s := by
  simp [prefLen, mCycleLen]

private lemma suffOdd_step {m : ℕ} (r : Fin m → ℕ) (j : Fin m) :
    suffOdd r j.val = genMCycleA r j + r j := by
  have hsplit : Finset.univ.filter (fun t : Fin m => j.val ≤ t.val) =
      insert j (Finset.univ.filter (fun t : Fin m => j.val < t.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : j ∉ Finset.univ.filter (fun t : Fin m => j.val < t.val) := by simp
  rw [suffOdd, hsplit, Finset.sum_insert hnot, genMCycleA, add_comm]

private lemma suffOdd_succ {m : ℕ} (r : Fin m → ℕ) (j : Fin m) :
    suffOdd r (j.val + 1) = genMCycleA r j := by
  dsimp [suffOdd, genMCycleA]
  rfl

private lemma prefLen_eq {m : ℕ} (r s : Fin m → ℕ) (j : Fin m) :
    prefLen r s j.val = genMCycleB r s j := rfl

private lemma prefLen_succ {m : ℕ} (r s : Fin m → ℕ) (j : Fin m) :
    prefLen r s (j.val + 1) = genMCycleB r s j + (r j + s j) := by
  have hsplit : Finset.univ.filter (fun t : Fin m => t.val < j.val + 1) =
      insert j (Finset.univ.filter (fun t : Fin m => t.val < j.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : j ∉ Finset.univ.filter (fun t : Fin m => t.val < j.val) := by simp
  rw [prefLen, hsplit, Finset.sum_insert hnot, genMCycleB, add_comm]

private lemma gen_mcycle_telescope {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    ∀ k (_hk : k ≤ m),
      (2 ^ prefLen r s k * 3 ^ suffOdd r k * x ⟨k % m, Nat.mod_lt _ hc.hm⟩ : ℤ) =
        (3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun t : Fin m => t.val < k),
          ((d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℤ) -
           (d * 3 ^ (genMCycleA r j) * 2 ^ (genMCycleB r s j + r j) : ℤ)) := by
  intro k hk
  induction k with
  | zero =>
    simp [prefLen_zero, suffOdd_zero]
  | succ k ih =>
    let j : Fin m := ⟨k, by omega⟩
    have hblk := gen_mcycle_block_eq hc j
    have hblkZ : (2 ^ (r j + s j) * x ⟨(k + 1) % m, Nat.mod_lt _ hc.hm⟩ : ℤ) +
        d * 2 ^ (r j) = 3 ^ (r j) * x j + d * 3 ^ (r j) := by
      exact_mod_cast hblk
    have hmul := congrArg
      (fun v : ℤ => (2 ^ genMCycleB r s j * 3 ^ genMCycleA r j : ℤ) * v) hblkZ
    have hstep :
        (2 ^ prefLen r s (k + 1) * 3 ^ suffOdd r (k + 1) *
          x ⟨(k + 1) % m, Nat.mod_lt _ hc.hm⟩ : ℤ) =
        (2 ^ prefLen r s k * 3 ^ suffOdd r k * x j : ℤ) +
        ((d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℤ) -
         (d * 3 ^ (genMCycleA r j) * 2 ^ (genMCycleB r s j + r j) : ℤ)) := by
      have hp1 : prefLen r s (k + 1) = genMCycleB r s j + (r j + s j) := prefLen_succ r s j
      have hs1 : suffOdd r (k + 1) = genMCycleA r j := suffOdd_succ r j
      have hp0 : prefLen r s k = genMCycleB r s j := prefLen_eq r s j
      have hs0 : suffOdd r k = genMCycleA r j + r j := suffOdd_step r j
      rw [hp1, hs1, hp0, hs0]
      simp only [pow_add] at hmul ⊢
      linarith
    have hmod_j : (⟨k % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = j := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have ih' := ih (by omega)
    rw [hmod_j] at ih'
    have hsplit : Finset.univ.filter (fun t : Fin m => t.val < k + 1) =
        insert j (Finset.univ.filter (fun t : Fin m => t.val < k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp [j]; omega
    have hnot : j ∉ Finset.univ.filter (fun t : Fin m => t.val < k) := by
      simp [j]
    rw [hsplit, Finset.sum_insert hnot, hstep, ih']
    ring

private lemma genMCycleTuple_sum_eq_expr {d m : ℕ} (hm : 0 < m) (x r s : Fin m → ℕ) :
    ∑ i : Fin (2 * m + 2), genMCycleTuple d m hm x r s i =
      (2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℤ) -
      (3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℤ) -
      ∑ j : Fin m, (d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℤ) +
      ∑ j : Fin m, (d * 3 ^ (genMCycleA r j) * 2 ^ (genMCycleB r s j + r j) : ℤ) := by
  let f : ℕ → ℤ := fun k =>
    if k = 0 then (2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℕ)
    else if k = 1 then -((3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℕ) : ℤ)
    else if hk1 : k < 2 + m then
      -((d * 3 ^ (genMCycleA r ⟨k - 2, by omega⟩ + r ⟨k - 2, by omega⟩) *
        2 ^ (genMCycleB r s ⟨k - 2, by omega⟩) : ℕ) : ℤ)
    else if hk2 : k < 2 * m + 2 then
      ((d * 3 ^ (genMCycleA r ⟨k - 2 - m, by omega⟩) *
        2 ^ (genMCycleB r s ⟨k - 2 - m, by omega⟩ +
          r ⟨k - 2 - m, by omega⟩) : ℕ) : ℤ)
    else 0
  have heq : ∑ i : Fin (2 * m + 2), genMCycleTuple d m hm x r s i =
      ∑ k ∈ Finset.range (2 * m + 2), f k := by
    have h1 : ∑ i : Fin (2 * m + 2), genMCycleTuple d m hm x r s i =
        ∑ i : Fin (2 * m + 2), f i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      simp [genMCycleTuple, f, hi]
    rw [h1, Fin.sum_univ_eq_sum_range f]
  rw [heq]
  have h1 : 2 * m + 2 = (2 + m) + m := by omega
  rw [h1, Finset.sum_range_add]
  have h2 : 2 + m = 2 + m := rfl
  rw [Finset.sum_range_add]
  have h01 : ∑ k ∈ Finset.range 2, f k =
      (2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℤ) - (3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℤ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]; ring
  have hmid : ∑ k ∈ Finset.range m, f (2 + k) =
      -∑ j : Fin m, (d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < m := j.isLt
    have hlt : 2 + j.val < 2 + m := by omega
    have hne0 : 2 + j.val ≠ 0 := by omega
    have hne1 : 2 + j.val ≠ 1 := by omega
    have hsub : 2 + j.val - 2 = j.val := by omega
    simp only [f, hne0, hne1, ↓reduceIte, hlt, ↓reduceDIte]
    have hfin : (⟨2 + j.val - 2, by omega⟩ : Fin m) = j := by ext; exact hsub
    rw [hfin]; push_cast; rfl
  have hlast : ∑ k ∈ Finset.range m, f (2 + m + k) =
      ∑ j : Fin m, (d * 3 ^ (genMCycleA r j) * 2 ^ (genMCycleB r s j + r j) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < m := j.isLt
    have hnot1 : ¬ (2 + m + j.val < 2 + m) := by omega
    have hlt2 : 2 + m + j.val < 2 * m + 2 := by omega
    have hne0 : 2 + m + j.val ≠ 0 := by omega
    have hne1 : 2 + m + j.val ≠ 1 := by omega
    have hsub : 2 + m + j.val - 2 - m = j.val := by omega
    simp only [f, hne0, hne1, ↓reduceIte, hnot1, hlt2, ↓reduceDIte]
    have hfin : (⟨2 + m + j.val - 2 - m, by omega⟩ : Fin m) = j := by ext; exact hsub
    rw [hfin]; push_cast; rfl
  rw [h01, hmid, hlast]
  ring

/-- Exact `(2m + 2)`-term `{2, 3}`-unit zero-sum identity for any generalized `3x+d` `m`-cycle. -/
theorem genMCycleTuple_sum_eq_zero {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    ∑ i : Fin (2 * m + 2), genMCycleTuple d m hc.hm x r s i = 0 := by
  have htel := gen_mcycle_telescope hc m (le_refl m)
  have hmod : (⟨m % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = ⟨0, hc.hm⟩ := by ext; simp
  rw [prefLen_self, suffOdd_self, pow_zero, mul_one, hmod] at htel
  have hall : (Finset.univ.filter (fun t : Fin m => t.val < m)) = Finset.univ := by
    ext t; simp
  rw [hall, Finset.sum_sub_distrib] at htel
  rw [genMCycleTuple_sum_eq_expr hc.hm x r s]
  linarith

/-- Every entry of `genMCycleTuple` is strictly nonzero. -/
theorem genMCycleTuple_ne_zero {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin (2 * m + 2)) :
    genMCycleTuple d m hc.hm x r s i ≠ 0 := by
  have hd_pos : 0 < d := by have := hc.hd; omega
  have hx0_pos : 0 < x ⟨0, hc.hm⟩ := hc.hx ⟨0, hc.hm⟩
  unfold genMCycleTuple
  split_ifs with h0 h1 h2
  · exact_mod_cast (Nat.mul_pos (by positivity) hx0_pos).ne'
  · have : 0 < 3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ := Nat.mul_pos (by positivity) hx0_pos
    omega
  · have : 0 < d * 3 ^ (genMCycleA r ⟨i.val - 2, by omega⟩ + r ⟨i.val - 2, by omega⟩) *
        2 ^ (genMCycleB r s ⟨i.val - 2, by omega⟩) := by positivity
    omega
  · exact_mod_cast (by positivity :
      0 < d * 3 ^ (genMCycleA r ⟨i.val - 2 - m, by omega⟩) *
        2 ^ (genMCycleB r s ⟨i.val - 2 - m, by omega⟩ + r ⟨i.val - 2 - m, by omega⟩)).ne'

/-- The gcd of all entries of `genMCycleTuple` divides `d` (hence is at most `d`). -/
theorem genMCycleTuple_gcd_dvd {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    (Finset.univ.gcd (genMCycleTuple d m hc.hm x r s)).natAbs ∣ d := by
  set g := (Finset.univ.gcd (genMCycleTuple d m hc.hm x r s)).natAbs
  have hm : 0 < m := hc.hm
  let iA : Fin (2 * m + 2) := ⟨2, by omega⟩
  let iB : Fin (2 * m + 2) := ⟨2 * m + 1, by omega⟩
  have hgA_int : (g : ℤ) ∣ genMCycleTuple d m hm x r s iA := by
    have h1 := Finset.gcd_dvd (f := genMCycleTuple d m hm x r s) (Finset.mem_univ iA)
    exact (Int.natAbs_dvd_natAbs.mpr h1) |> Int.natCast_dvd.mpr
  have hgB_int : (g : ℤ) ∣ genMCycleTuple d m hm x r s iB := by
    have h1 := Finset.gcd_dvd (f := genMCycleTuple d m hm x r s) (Finset.mem_univ iB)
    exact (Int.natAbs_dvd_natAbs.mpr h1) |> Int.natCast_dvd.mpr
  have hvalA : (genMCycleTuple d m hm x r s iA).natAbs =
      d * 3 ^ (genMCycleA r ⟨0, hm⟩ + r ⟨0, hm⟩) := by
    have hB0 : genMCycleB r s ⟨0, hm⟩ = 0 := by
      simp [genMCycleB]
    have hlt : (2 : ℕ) < 2 + m := by omega
    simp only [genMCycleTuple, iA, hlt, hB0, ↓reduceDIte, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      Nat.sub_self, pow_zero, mul_one, Int.natAbs_neg]
    exact Int.natAbs_natCast _
  have hvalB : (genMCycleTuple d m hm x r s iB).natAbs =
      d * 2 ^ (genMCycleB r s ⟨m - 1, by omega⟩ + r ⟨m - 1, by omega⟩) := by
    have hAm : genMCycleA r ⟨m - 1, by omega⟩ = 0 := by
      have hempty : Finset.univ.filter (fun t : Fin m => m - 1 < t.val) = ∅ := by
        ext t; simp; omega
      simp [genMCycleA, hempty]
    have hnot1 : ¬ (2 * m + 1 < 2 + m) := by omega
    have hne0 : 2 * m + 1 ≠ 0 := by omega
    have hne1 : 2 * m + 1 ≠ 1 := by omega
    have hsub : 2 * m + 1 - 2 - m = m - 1 := by omega
    simp only [genMCycleTuple, iB, hne0, hne1, ↓reduceIte, hnot1, ↓reduceDIte]
    have hfin : (⟨2 * m + 1 - 2 - m, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
      ext; exact hsub
    rw [hfin, hAm, pow_zero, mul_one]
    exact Int.natAbs_natCast _
  have hgA : g ∣ d * 3 ^ (genMCycleA r ⟨0, hm⟩ + r ⟨0, hm⟩) := by
    rw [← hvalA]; exact Int.natCast_dvd.mp hgA_int
  have hgB : g ∣ d * 2 ^ (genMCycleB r s ⟨m - 1, by omega⟩ + r ⟨m - 1, by omega⟩) := by
    rw [← hvalB]; exact Int.natCast_dvd.mp hgB_int
  have hcop : Nat.Coprime
      (3 ^ (genMCycleA r ⟨0, hm⟩ + r ⟨0, hm⟩))
      (2 ^ (genMCycleB r s ⟨m - 1, by omega⟩ + r ⟨m - 1, by omega⟩)) :=
    (by decide : Nat.Coprime 3 2).pow _ _
  have hgd : g ∣ Nat.gcd
      (d * 3 ^ (genMCycleA r ⟨0, hm⟩ + r ⟨0, hm⟩))
      (d * 2 ^ (genMCycleB r s ⟨m - 1, by omega⟩ + r ⟨m - 1, by omega⟩)) :=
    Nat.dvd_gcd hgA hgB
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgd
  exact hgd

/-- Every prime dividing any entry of `genMCycleTuple` divides `6 * d * x ⟨0, hm⟩`. -/
theorem genMCycleTuple_prime_dvd {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin (2 * m + 2)) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ (genMCycleTuple d m hc.hm x r s i).natAbs) :
    p ∣ 6 * d * x ⟨0, hc.hm⟩ := by
  have h2 : (2 : ℕ) ∣ 6 * d * x ⟨0, hc.hm⟩ := by
    exact ⟨3 * d * x ⟨0, hc.hm⟩, by ring⟩
  have h3 : (3 : ℕ) ∣ 6 * d * x ⟨0, hc.hm⟩ := by
    exact ⟨2 * d * x ⟨0, hc.hm⟩, by ring⟩
  have hd : d ∣ 6 * d * x ⟨0, hc.hm⟩ := by
    exact ⟨6 * x ⟨0, hc.hm⟩, by ring⟩
  have hx : x ⟨0, hc.hm⟩ ∣ 6 * d * x ⟨0, hc.hm⟩ := by
    exact ⟨6 * d, by ring⟩
  unfold genMCycleTuple at hdvd
  split_ifs at hdvd with h0 h1 h2_lt
  · rw [Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp2 | hpx
    · exact (hp.dvd_of_dvd_pow hp2).trans h2
    · exact hpx.trans hx
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp3 | hpx
    · exact (hp.dvd_of_dvd_pow hp3).trans h3
    · exact hpx.trans hx
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpd3 | hp2
    · rcases hp.dvd_mul.mp hpd3 with hpd | hp3
      · exact hpd.trans hd
      · exact (hp.dvd_of_dvd_pow hp3).trans h3
    · exact (hp.dvd_of_dvd_pow hp2).trans h2
  · rw [Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpd3 | hp2
    · rcases hp.dvd_mul.mp hpd3 with hpd | hp3
      · exact hpd.trans hd
      · exact (hp.dvd_of_dvd_pow hp3).trans h3
    · exact (hp.dvd_of_dvd_pow hp2).trans h2

/-! ## 4. Exponential, Linear-Form, and Baker-Free Valley Bounds -/

private lemma prod_x_next_eq {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ) :
    ∏ i : Fin m, x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = ∏ i : Fin m, x i := by
  refine Finset.prod_bij (fun i _ => (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    simp only [Fin.mk.injEq] at hab
    ext
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 = m <;> by_cases hb1 : b.val + 1 = m
    · omega
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
  · intro b _
    by_cases hb0 : b.val = 0
    · refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [hb0, Nat.sub_add_cancel hm]
    · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [Nat.sub_add_cancel (by omega : 1 ≤ b.val), Nat.mod_eq_of_lt b.isLt]

/-- Generalized Simons–de Weger exponential product inequalities for any `3x+d` `m`-cycle
whose valleys satisfy `∀ i, xmin ≤ x i` (`1 ≤ xmin`). -/
theorem gen_mcycle_prod_bounds {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    3 ^ mCycleOddSteps r < 2 ^ mCycleLen r s ∧
      2 ^ mCycleLen r s * xmin ^ m < 3 ^ mCycleOddSteps r * (xmin + d) ^ m := by
  have hm := hc.hm
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let next : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  have hblk_lo : ∀ i : Fin m, 3 ^ (r i) * x i < 2 ^ (r i + s i) * x (next i) := by
    intro i
    have heq := gen_mcycle_block_eq hc i
    have hr1 := hc.hr i
    have h23 : 2 ^ (r i) < 3 ^ (r i) := Nat.pow_lt_pow_left (by omega) (by omega)
    have hd23 : d * 2 ^ (r i) < d * 3 ^ (r i) := Nat.mul_lt_mul_of_pos_left h23 hd_pos
    dsimp [next]; omega
  have hblk_hi : ∀ i : Fin m,
      2 ^ (r i + s i) * x (next i) * xmin < 3 ^ (r i) * x i * (xmin + d) := by
    intro i
    have heq := gen_mcycle_block_eq hc i
    have hxi := hmin i
    have hd2_pos : 0 < d * 2 ^ (r i) := Nat.mul_pos hd_pos (by positivity)
    have hstep1 : 2 ^ (r i + s i) * x (next i) < 3 ^ (r i) * (x i + d) := by
      dsimp [next]; nlinarith
    have hmul1 := Nat.mul_lt_mul_of_pos_right hstep1 hxmin
    have hcross : (x i + d) * xmin ≤ x i * (xmin + d) := by nlinarith
    have hmul2 : 3 ^ (r i) * ((x i + d) * xmin) ≤ 3 ^ (r i) * (x i * (xmin + d)) :=
      Nat.mul_le_mul_left _ hcross
    nlinarith
  have hprod_x_pos : 0 < ∏ i : Fin m, x i := Finset.prod_pos fun i _ => hc.hx i
  have hprod_lo := Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => Nat.mul_pos (by positivity) (hc.hx i)) (fun i _ => hblk_lo i) hne
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_x_next_eq hm x] at hprod_lo
  have h3_lt_2 : 3 ^ mCycleOddSteps r < 2 ^ mCycleLen r s :=
    (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_lo
  have hprod_hi := Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => Nat.mul_pos (Nat.mul_pos (by positivity) (hc.hx (next i))) hxmin)
    (fun i _ => hblk_hi i) hne
  have hlhs : ∏ i : Fin m, (2 ^ (r i + s i) * x (next i) * xmin) =
      (2 ^ mCycleLen r s * xmin ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      prod_x_next_eq hm x, Finset.prod_const, Finset.card_fin]
    dsimp [mCycleLen]; ring
  have hrhs : ∏ i : Fin m, (3 ^ (r i) * x i * (xmin + d)) =
      (3 ^ mCycleOddSteps r * (xmin + d) ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_fin]
    dsimp [mCycleOddSteps]; ring
  rw [hlhs, hrhs] at hprod_hi
  exact ⟨h3_lt_2, (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_hi⟩

/-- Generalized Simons–de Weger real logarithmic linear-form upper bound:
`L * log 2 - K * log 3 < m * d / xmin`. -/
theorem gen_mcycle_linear_form_lt {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (mCycleLen r s : ℝ) * Real.log 2 - (mCycleOddSteps r : ℝ) * Real.log 3 <
      (m * d : ℝ) / (xmin : ℝ) := by
  have hprod := (gen_mcycle_prod_bounds hc hxmin hmin).2
  have hR : ((2 ^ mCycleLen r s * xmin ^ m : ℕ) : ℝ) <
      ((3 ^ mCycleOddSteps r * (xmin + d) ^ m : ℕ) : ℝ) := by exact_mod_cast hprod
  push_cast at hR
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := hc.hd; omega : 1 ≤ d)
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hratio : Real.log ((xmin : ℝ) + d) - Real.log xmin ≤ (d : ℝ) / xmin := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((xmin : ℝ) + d) / xmin)
    have h2 : ((xmin : ℝ) + d) / xmin - 1 = (d : ℝ) / xmin := by field_simp; ring
    linarith
  have hmul : (m : ℝ) * (Real.log ((xmin : ℝ) + d) - Real.log (xmin : ℝ)) ≤
      (m * d : ℝ) / (xmin : ℝ) := by
    calc
      (m : ℝ) * (Real.log ((xmin : ℝ) + d) - Real.log (xmin : ℝ))
        ≤ (m : ℝ) * ((d : ℝ) / xmin) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (m * d : ℝ) / xmin := by ring
  linarith

/-- Elementary Baker-free valley upper bound for any generalized `3x+d` `m`-cycle:
`xmin < m * d * 2 ^ L`. -/
theorem gen_mcycle_min_lt_two_pow {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) < (m * d : ℝ) * (2 : ℝ) ^ mCycleLen r s := by
  set K := mCycleOddSteps r
  set L := mCycleLen r s
  have h3_lt_2 : 3 ^ K < 2 ^ L := (gen_mcycle_prod_bounds hc hxmin hmin).1
  have hgap : (1 : ℝ) / (2 : ℝ) ^ L ≤ (L : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hratio_pos : (0 : ℝ) < (2 : ℝ) ^ L / (3 : ℝ) ^ K := by positivity
    have hsub : (1 : ℝ) / (2 : ℝ) ^ L ≤ 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ L := by
      have hle : (3 : ℝ) ^ K + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast h3_lt_2
      rw [one_sub_div (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_inv : 1 - (3 : ℝ) ^ K / (2 : ℝ) ^ L ≤
        Real.log ((2 : ℝ) ^ L / (3 : ℝ) ^ K) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hratio_pos)
      rw [Real.log_inv, inv_div] at h1
      linarith
    have hlog_eq : Real.log ((2 : ℝ) ^ L / (3 : ℝ) ^ K) =
        (L : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith
  have hup := gen_mcycle_linear_form_lt hc hxmin hmin
  have hlt : (1 : ℝ) / (2 : ℝ) ^ L < (m * d : ℝ) / (xmin : ℝ) := lt_of_le_of_lt hgap hup
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have := (div_lt_div_iff₀ h2L_pos hxmin_pos).mp hlt
  linarith

/-- Baker-combined polynomial valley upper bound for any generalized `3x+d` `m`-cycle:
`xmin < m * d * K ^ D / C_B`. -/
theorem gen_mcycle_min_lt_baker_poly {C_B : ℝ} {D d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (hCB : 0 < C_B) (hbaker : BakerLog23Bound C_B D)
    (hK2 : 2 ≤ mCycleOddSteps r) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    (xmin : ℝ) < (m * d : ℝ) * (mCycleOddSteps r : ℝ) ^ D / C_B := by
  set K := mCycleOddSteps r
  set L := mCycleLen r s
  have h3_lt_2 : 3 ^ K < 2 ^ L := (gen_mcycle_prod_bounds hc hxmin hmin).1
  have hlin_lo := hbaker K L hK2 h3_lt_2
  have hlin_hi := gen_mcycle_linear_form_lt hc hxmin hmin
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hden_pos : (0 : ℝ) < C_B / (K : ℝ) ^ D := by positivity
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hxmin
  have hlt : C_B / (K : ℝ) ^ D < (m * d : ℝ) / (xmin : ℝ) := lt_of_le_of_lt hlin_lo hlin_hi
  rw [lt_div_iff₀ hCB]
  have hmul2 := mul_lt_mul_of_pos_right hlt
    (by positivity : (0 : ℝ) < (K : ℝ) ^ D * (xmin : ℝ))
  have hl : C_B / (K : ℝ) ^ D * ((K : ℝ) ^ D * (xmin : ℝ)) = (xmin : ℝ) * C_B := by
    field_simp
  have hr : (m * d : ℝ) / (xmin : ℝ) * ((K : ℝ) ^ D * (xmin : ℝ)) =
      (m * d : ℝ) * (K : ℝ) ^ D := by
    field_simp
  linarith

end CollatzLab
