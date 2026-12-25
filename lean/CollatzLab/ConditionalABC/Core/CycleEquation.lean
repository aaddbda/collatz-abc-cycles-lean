/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Exact Cycle Equations for Generalized `qx + d` Maps

This module formalizes the exact affine run invariants, 1-circuit equations, 2-adic
`u`-reduction, `(2m+2)`-term `S`-unit zero-sum tuple `qxMCycleTuple`, and kernel-verified
regression witnesses for all odd `q ≥ 3` and odd `d ≥ 1` (`gcd(q, d) = 1`):

* `3x+1`: `[1]` (`m = 1, N = 1, L = 2`)
* `3x+5`: `[1]`, `[5]`, `[19, 31, 49]`
* `5x+1`: `[1, 3]` (`m = 1, N = 2, L = 5`), `[13, 33, 83]` (`m = 1, N = 3, L = 7`),
  `[17, 43, 27]` (`m = 2, N = 3, L = 7`).

All regression anchors are verified purely by kernel reduction (`decide`/`omega`), with zero
`native_decide` and zero `sorry`.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Core

/-! ## 1. Compressed Generalized `qx + d` Map and Affine Run Invariants -/

/-- Compressed generalized `qx + d` map: `n / 2` if even, `(q * n + d) / 2` if odd. -/
def qxCollatzT (q d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (q * n + d) / 2

lemma qxCollatzT_even (q d n : ℕ) : qxCollatzT q d (2 * n) = n := by
  simp [qxCollatzT]

lemma qxCollatzT_odd {q d n : ℕ} (hq : q % 2 = 1) (hd : d % 2 = 1) (hn : n % 2 = 1) :
    2 * qxCollatzT q d n = q * n + d := by
  simp only [qxCollatzT, hn, one_ne_zero, ↓reduceIte]
  have h1 : (q * n) % 2 = 1 := by rw [Nat.mul_mod, hq, hn]
  omega

/-- Exact affine invariant along `k` consecutive odd steps of `qxCollatzT q d`:
`2 ^ k * ((q - 2) * T^[k](x) + d) = q ^ k * ((q - 2) * x + d)`. -/
theorem qxCollatzT_odd_run {q d : ℕ} (hq3 : 3 ≤ q) (hq : q % 2 = 1) (hd : d % 2 = 1)
    (x k : ℕ) (hodd : ∀ j < k, ((qxCollatzT q d)^[j] x) % 2 = 1) :
    ∀ j ≤ k, 2 ^ j * ((q - 2) * (qxCollatzT q d)^[j] x + d) = q ^ j * ((q - 2) * x + d) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : ((qxCollatzT q d)^[j] x) % 2 = 1 := hodd j (by omega)
    have hstep : 2 * ((q - 2) * qxCollatzT q d ((qxCollatzT q d)^[j] x) + d) =
        q * ((q - 2) * (qxCollatzT q d)^[j] x + d) := by
      have ho := qxCollatzT_odd hq hd hm
      zify [show 2 ≤ q by omega] at ho ⊢
      nlinarith
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep, mul_left_comm,
      ih (by omega), ← mul_assoc, ← pow_succ']

/-- Along `k` consecutive odd steps of `qxCollatzT q d`, `2 ^ k ∣ (q - 2) * x + d`. -/
theorem qxCollatzT_odd_run_dvd {q d : ℕ} (hq3 : 3 ≤ q) (hq : q % 2 = 1) (hd : d % 2 = 1)
    {x k : ℕ} (hodd : ∀ j < k, ((qxCollatzT q d)^[j] x) % 2 = 1) :
    2 ^ k ∣ (q - 2) * x + d := by
  have heq := qxCollatzT_odd_run hq3 hq hd x k hodd k le_rfl
  have hdvd : 2 ^ k ∣ q ^ k * ((q - 2) * x + d) :=
    ⟨(q - 2) * (qxCollatzT q d)^[k] x + d, heq.symm⟩
  have hcop2q : Nat.Coprime 2 q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 := Nat.gcd_dvd_left 2 q
    have h2 := Nat.gcd_dvd_right 2 q
    have hle := Nat.le_of_dvd (by decide) h1
    have hpos := Nat.gcd_pos_of_pos_left q (by decide : 0 < 2)
    by_contra hne
    have hg2 : Nat.gcd 2 q = 2 := by omega
    rw [hg2] at h2
    omega
  exact (hcop2q.pow k k).dvd_of_dvd_mul_left hdvd

/-- Exact scaling invariant along `b` consecutive even steps of `qxCollatzT q d`. -/
theorem qxCollatzT_even_run (q d y b : ℕ)
    (heven : ∀ j < b, ((qxCollatzT q d)^[j] y) % 2 = 0) :
    ∀ j ≤ b, 2 ^ j * (qxCollatzT q d)^[j] y = y := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := heven j (by omega)
    have hy_eq : (qxCollatzT q d)^[j] y = 2 * ((qxCollatzT q d)^[j] y / 2) := by omega
    have hstep : 2 * qxCollatzT q d ((qxCollatzT q d)^[j] y) = (qxCollatzT q d)^[j] y := by
      rw [hy_eq, qxCollatzT_even]
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
    exact ih (by omega)

/-! ## 2. Generalized `qx + d` 1-Circuits and 2-Adic `u`-Reduction -/

/-- A compressed generalized `qx + d` 1-circuit `(x, n, b)` with odd `q ≥ 3`, odd `d ≥ 1`,
and `gcd(q, d) = 1`. -/
structure IsQxOneCircuit (q d x n b : ℕ) : Prop where
  hq3 : 3 ≤ q
  hq_odd : q % 2 = 1
  hd_odd : d % 2 = 1
  hcop : Nat.Coprime q d
  hx : 1 ≤ x
  hn : 1 ≤ n
  hb : 1 ≤ b
  odd_steps : ∀ j < n, ((qxCollatzT q d)^[j] x) % 2 = 1
  even_steps : ∀ j < b, ((qxCollatzT q d)^[j] ((qxCollatzT q d)^[n] x)) % 2 = 0
  period : (qxCollatzT q d)^[b] ((qxCollatzT q d)^[n] x) = x

/-- Exact generalized Steiner equation:
`q ^ n < 2 ^ (n + b)` and `(q - 2) * (2 ^ (n + b) - q ^ n) * x = d * (q ^ n - 2 ^ n)`. -/
theorem qx_one_circuit_eq {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    q ^ n < 2 ^ (n + b) ∧ 2 ^ n ≤ q ^ n ∧
      (q - 2) * (2 ^ (n + b) - q ^ n) * x = d * (q ^ n - 2 ^ n) := by
  have hodd := qxCollatzT_odd_run hc.hq3 hc.hq_odd hc.hd_odd x n hc.odd_steps n le_rfl
  have heven := qxCollatzT_even_run q d ((qxCollatzT q d)^[n] x) b hc.even_steps b le_rfl
  rw [hc.period] at heven
  have hcomb : (q - 2) * 2 ^ (n + b) * x + d * 2 ^ n =
      (q - 2) * q ^ n * x + d * q ^ n := by
    have h1 : 2 ^ n * ((q - 2) * (qxCollatzT q d)^[n] x + d) =
        (q - 2) * 2 ^ (n + b) * x + d * 2 ^ n := by
      calc
        2 ^ n * ((q - 2) * (qxCollatzT q d)^[n] x + d)
          = (q - 2) * (2 ^ n * (2 ^ b * x)) + d * 2 ^ n := by rw [← heven]; ring
        _ = (q - 2) * 2 ^ (n + b) * x + d * 2 ^ n := by rw [pow_add]; ring
    have h2 : q ^ n * ((q - 2) * x + d) = (q - 2) * q ^ n * x + d * q ^ n := by ring
    rw [← h1, hodd, h2]
  have hd_pos : 1 ≤ d := by have := hc.hd_odd; omega
  have hqm2_pos : 1 ≤ q - 2 := by have := hc.hq3; omega
  have h2q : 2 ^ n < q ^ n :=
    Nat.pow_lt_pow_left (by have := hc.hq3; omega) (by have := hc.hn; omega)
  have hd2q : d * 2 ^ n < d * q ^ n := Nat.mul_lt_mul_of_pos_left h2q hd_pos
  have hlt : q ^ n < 2 ^ (n + b) := by
    by_contra hle
    have hmul : (q - 2) * 2 ^ (n + b) * x ≤ (q - 2) * q ^ n * x :=
      Nat.mul_le_mul_right x (Nat.mul_le_mul_left (q - 2) (Nat.le_of_not_lt hle))
    omega
  refine ⟨hlt, Nat.le_of_lt h2q, ?_⟩
  zify [Nat.le_of_lt hlt, Nat.le_of_lt h2q] at hcomb ⊢
  linarith

/-- 2-adic `u`-reduction eliminating `x` and `q ^ n` on the RHS:
`(q - 2) * x + d = 2 ^ n * u` and `(2 ^ (n + b) - q ^ n) * u = d * (2 ^ b - 1)`. -/
theorem qx_one_circuit_u_eq {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    ∃ u : ℕ, 1 ≤ u ∧ (q - 2) * x + d = 2 ^ n * u ∧
      (2 ^ (n + b) - q ^ n) * u = d * (2 ^ b - 1) := by
  have hdvd := qxCollatzT_odd_run_dvd hc.hq3 hc.hq_odd hc.hd_odd hc.odd_steps
  rcases hdvd with ⟨u, hu_eq⟩
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hzu : u = 0 := by omega
    rw [hzu, mul_zero] at hu_eq
    have : 1 ≤ d := by have := hc.hd_odd; omega
    omega
  refine ⟨u, hu_pos, hu_eq, ?_⟩
  rcases qx_one_circuit_eq hc with ⟨hlt, h2q, heq⟩
  have hmul : 2 ^ n * ((2 ^ (n + b) - q ^ n) * u) = 2 ^ n * (d * (2 ^ b - 1)) := by
    have h_lhs : 2 ^ n * ((2 ^ (n + b) - q ^ n) * u) =
        (2 ^ (n + b) - q ^ n) * ((q - 2) * x + d) := by
      rw [hu_eq]; ring
    rw [h_lhs, mul_add]
    have h1 : (2 ^ (n + b) - q ^ n) * ((q - 2) * x) =
        (q - 2) * (2 ^ (n + b) - q ^ n) * x := by ring
    rw [h1, heq]
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    zify [h2q, Nat.le_of_lt hlt, h2b]
    rw [pow_add]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n) hmul

/-- Sharp upper exponential ratio for any `qx + d` 1-circuit:
`2 ^ (n + b) < (1 + d) * q ^ n`. -/
theorem qx_one_circuit_two_pow_b_lt {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    2 ^ (n + b) < (1 + d) * q ^ n := by
  rcases qx_one_circuit_eq hc with ⟨hlt, h2q, heq⟩
  have hqm2 : 1 ≤ q - 2 := by have := hc.hq3; omega
  have hmul : 2 ^ (n + b) - q ^ n ≤ d * (q ^ n - 2 ^ n) := by
    calc
      2 ^ (n + b) - q ^ n = 1 * (2 ^ (n + b) - q ^ n) * 1 := by ring
      _ ≤ (q - 2) * (2 ^ (n + b) - q ^ n) * x :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hqm2) hc.hx
      _ = d * (q ^ n - 2 ^ n) := heq
  have hd_pos : 1 ≤ d := by have := hc.hd_odd; omega
  have hd2n_pos : 0 < d * 2 ^ n := Nat.mul_pos hd_pos (by positivity)
  have hsub : d * (q ^ n - 2 ^ n) < d * q ^ n := by
    rw [Nat.mul_sub]
    have : d * 2 ^ n ≤ d * q ^ n := Nat.mul_le_mul_left d h2q
    omega
  rw [add_mul, one_mul]
  omega

/-- Elementary upper bound `x < d * q ^ n` for any `qx + d` 1-circuit. -/
theorem qx_one_circuit_x_lt {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    x < d * q ^ n := by
  rcases qx_one_circuit_eq hc with ⟨hlt, h2q, heq⟩
  have hdiff : 1 ≤ (q - 2) * (2 ^ (n + b) - q ^ n) :=
    Nat.mul_pos (by have := hc.hq3; omega) (by omega)
  have hx_le : x ≤ d * (q ^ n - 2 ^ n) := by
    calc
      x = 1 * x := (Nat.one_mul x).symm
      _ ≤ (q - 2) * (2 ^ (n + b) - q ^ n) * x := Nat.mul_le_mul_right x hdiff
      _ = d * (q ^ n - 2 ^ n) := heq
  have hd_pos : 1 ≤ d := by have := hc.hd_odd; omega
  have hd2n_pos : 0 < d * 2 ^ n := Nat.mul_pos hd_pos (by positivity)
  have hlt_rhs : d * (q ^ n - 2 ^ n) < d * q ^ n := by
    rw [Nat.mul_sub]
    have : d * 2 ^ n ≤ d * q ^ n := Nat.mul_le_mul_left d h2q
    omega
  exact lt_of_le_of_lt hx_le hlt_rhs

/-- Non-degeneracy of the 4-term `qx + d` 1-circuit tuple:
all three 2-term subsums involving `a₀` are strictly nonzero. -/
theorem qx_one_circuit_four_term_nondegenerate {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    let a0 : ℤ := ((q - 2) * 2 ^ (n + b) * x : ℕ)
    let a1 : ℤ := -(((q - 2) * q ^ n * x : ℕ) : ℤ)
    let a2 : ℤ := -((d * q ^ n : ℕ) : ℤ)
    let a3 : ℤ := (d * 2 ^ n : ℕ)
    a0 + a1 + a2 + a3 = 0 ∧ a0 + a1 ≠ 0 ∧ a0 + a2 ≠ 0 ∧ a0 + a3 ≠ 0 := by
  rcases qx_one_circuit_eq hc with ⟨hlt, h2q, heq⟩
  have hqm2 : 0 < q - 2 := by have := hc.hq3; omega
  have hsum : (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) +
      -(((q - 2) * q ^ n * x : ℕ) : ℤ) +
      -((d * q ^ n : ℕ) : ℤ) + ((d * 2 ^ n : ℕ) : ℤ) = 0 := by
    have hzZ : (((q - 2) * (2 ^ (n + b) - q ^ n) * x : ℕ) : ℤ) =
        ((d * (q ^ n - 2 ^ n) : ℕ) : ℤ) := by exact_mod_cast heq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hlt),
      Nat.cast_mul, Nat.cast_sub h2q] at hzZ
    push_cast at hzZ ⊢
    linarith
  have hs1 : (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) +
      -(((q - 2) * q ^ n * x : ℕ) : ℤ) ≠ 0 := by
    have hlt' : (q - 2) * q ^ n * x < (q - 2) * 2 ^ (n + b) * x :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt hqm2) hc.hx
    have hltZ : (((q - 2) * q ^ n * x : ℕ) : ℤ) <
        (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) := by exact_mod_cast hlt'
    linarith
  have hs2 : (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) + -((d * q ^ n : ℕ) : ℤ) ≠ 0 := by
    intro h0
    have hEqN : (q - 2) * q ^ n * x = d * 2 ^ n := by
      have hEqZ : (((q - 2) * q ^ n * x : ℕ) : ℤ) = ((d * 2 ^ n : ℕ) : ℤ) := by linarith
      exact_mod_cast hEqZ
    have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.hn
    have hqm2_odd : (q - 2) % 2 = 1 := by have := hc.hq3; have := hc.hq_odd; omega
    have hq_pow_odd : ∀ t : ℕ, q ^ t % 2 = 1 := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hc.hq_odd]
    have hlhs_odd : ((q - 2) * q ^ n * x) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod (q - 2), hqm2_odd, hq_pow_odd n, hx_odd]
    have h2_dvd : 2 ∣ d * 2 ^ n := dvd_mul_of_dvd_right (dvd_pow_self 2 (by have := hc.hn; omega)) d
    rw [← hEqN] at h2_dvd
    omega
  have hs3 : (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) + ((d * 2 ^ n : ℕ) : ℤ) ≠ 0 := by
    have h1 : (0 : ℤ) < (((q - 2) * 2 ^ (n + b) * x : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hqm2 (by positivity)) hc.hx
    have h2 : (0 : ℤ) ≤ ((d * 2 ^ n : ℕ) : ℤ) := by positivity
    linarith
  exact ⟨hsum, hs1, hs2, hs3⟩

/-! ## 3. Generalized `qx + d` `m`-Cycles and `(2m + 2)`-Term `S`-Unit Tuple -/

/-- A compressed generalized `qx + d` `m`-cycle with odd `q ≥ 3`, odd `d ≥ 1`, `gcd(q, d) = 1`. -/
structure IsQxMCycle (q d m : ℕ) (x ks bs : Fin m → ℕ) : Prop where
  hq3 : 3 ≤ q
  hq_odd : q % 2 = 1
  hd_odd : d % 2 = 1
  hcop : Nat.Coprime q d
  hm : 1 ≤ m
  hx : ∀ i, 1 ≤ x i
  hk : ∀ i, 1 ≤ ks i
  hb : ∀ i, 1 ≤ bs i
  odd_steps : ∀ i, ∀ j < ks i, ((qxCollatzT q d)^[j] (x i)) % 2 = 1
  even_steps : ∀ i, ∀ j < bs i, ((qxCollatzT q d)^[j] ((qxCollatzT q d)^[ks i] (x i))) % 2 = 0
  transition : ∀ i : Fin m,
    (qxCollatzT q d)^[bs i] ((qxCollatzT q d)^[ks i] (x i)) =
      x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Embed a `qx + d` 1-circuit as a 1-cycle (`m = 1`). -/
theorem isQxMCycle_of_oneCircuit {q d x n b : ℕ} (hc : IsQxOneCircuit q d x n b) :
    IsQxMCycle q d 1 (fun _ => x) (fun _ => n) (fun _ => b) where
  hq3 := hc.hq3
  hq_odd := hc.hq_odd
  hd_odd := hc.hd_odd
  hcop := hc.hcop
  hm := le_rfl
  hx _ := hc.hx
  hk _ := hc.hn
  hb _ := hc.hb
  odd_steps _ := hc.odd_steps
  even_steps _ := hc.even_steps
  transition _ := hc.period

/-- Total odd steps `N = ∑ ks j`. -/
def qxMCycleN {m : ℕ} (ks : Fin m → ℕ) : ℕ := ∑ j : Fin m, ks j

/-- Total compressed steps `L = ∑ (ks j + bs j)`. -/
def qxMCycleL {m : ℕ} (ks bs : Fin m → ℕ) : ℕ := ∑ j : Fin m, (ks j + bs j)

/-- Suffix odd-step sum strictly after block `j`. -/
def qxMCycleA {m : ℕ} (ks : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => j.val < t.val), ks t

/-- Prefix total-step sum strictly before block `j`. -/
def qxMCycleB {m : ℕ} (ks bs : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < j.val), (ks t + bs t)

/-- Exact block affine equation for a `qx + d` `m`-cycle. -/
theorem qx_mcycle_block_eq {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (i : Fin m) :
    (q - 2) * 2 ^ (ks i + bs i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ + d * 2 ^ (ks i) =
      (q - 2) * q ^ (ks i) * x i + d * q ^ (ks i) := by
  have hodd := qxCollatzT_odd_run hc.hq3 hc.hq_odd hc.hd_odd (x i) (ks i) (hc.odd_steps i)
    (ks i) le_rfl
  have heven := qxCollatzT_even_run q d ((qxCollatzT q d)^[ks i] (x i)) (bs i)
    (hc.even_steps i) (bs i) le_rfl
  rw [hc.transition i] at heven
  calc
    (q - 2) * 2 ^ (ks i + bs i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ + d * 2 ^ (ks i)
      = 2 ^ (ks i) * ((q - 2) * (2 ^ (bs i) *
          x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩) + d) := by rw [pow_add]; ring
    _ = 2 ^ (ks i) * ((q - 2) * (qxCollatzT q d)^[ks i] (x i) + d) := by rw [heven]
    _ = q ^ (ks i) * ((q - 2) * x i + d) := hodd
    _ = (q - 2) * q ^ (ks i) * x i + d * q ^ (ks i) := by ring

/-- The `(2m + 2)`-term integer `S`-unit tuple for a `qx + d` `m`-cycle:
* `a 0 = (q - 2) * 2 ^ L * x 0`
* `a 1 = -(q - 2) * q ^ N * x 0`
* `a (2 + j) = -d * q ^ (A j + ks j) * 2 ^ (B j)`
* `a (2 + m + j) = d * q ^ (A j) * 2 ^ (B j + ks j)`. -/
def qxMCycleTuple (q d m : ℕ) (hm : 0 < m) (x ks bs : Fin m → ℕ)
    (i : Fin (2 * m + 2)) : ℤ :=
  if i.val = 0 then
    ((q - 2) * 2 ^ qxMCycleL ks bs * x ⟨0, hm⟩ : ℕ)
  else if i.val = 1 then
    -(((q - 2) * q ^ qxMCycleN ks * x ⟨0, hm⟩ : ℕ) : ℤ)
  else if h1 : i.val < 2 + m then
    -((d * q ^ (qxMCycleA ks ⟨i.val - 2, by omega⟩ + ks ⟨i.val - 2, by omega⟩) *
      2 ^ (qxMCycleB ks bs ⟨i.val - 2, by omega⟩) : ℕ) : ℤ)
  else
    ((d * q ^ (qxMCycleA ks ⟨i.val - 2 - m, by omega⟩) *
      2 ^ (qxMCycleB ks bs ⟨i.val - 2 - m, by omega⟩ +
        ks ⟨i.val - 2 - m, by omega⟩) : ℕ) : ℤ)

private def prefLen {m : ℕ} (ks bs : Fin m → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < t), (ks i + bs i)

private def suffOdd {m : ℕ} (ks : Fin m → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => t ≤ i.val), ks i

private lemma prefLen_zero {m : ℕ} (ks bs : Fin m → ℕ) : prefLen ks bs 0 = 0 := by
  simp [prefLen]

private lemma suffOdd_zero {m : ℕ} (ks : Fin m → ℕ) : suffOdd ks 0 = qxMCycleN ks := by
  simp [suffOdd, qxMCycleN]

private lemma prefLen_self {m : ℕ} (ks bs : Fin m → ℕ) : prefLen ks bs m = qxMCycleL ks bs := by
  simp [prefLen, qxMCycleL]

private lemma suffOdd_self {m : ℕ} (ks : Fin m → ℕ) : suffOdd ks m = 0 := by
  have he : Finset.univ.filter (fun i : Fin m => m ≤ i.val) = ∅ := by
    ext i; simp
  simp [suffOdd, he]

private lemma prefLen_succ {m : ℕ} (ks bs : Fin m → ℕ) {t : ℕ} (ht : t < m) :
    prefLen ks bs (t + 1) = prefLen ks bs t + (ks ⟨t, ht⟩ + bs ⟨t, ht⟩) := by
  let j : Fin m := ⟨t, ht⟩
  have h1 : Finset.univ.filter (fun i : Fin m => i.val < t + 1) =
      insert j (Finset.univ.filter (fun i : Fin m => i.val < t)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j]; omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin m => i.val < t) := by
    simp [j]
  unfold prefLen
  rw [h1, Finset.sum_insert hnot, add_comm]

private lemma suffOdd_eq_add {m : ℕ} (ks : Fin m → ℕ) {t : ℕ} (ht : t < m) :
    suffOdd ks t = suffOdd ks (t + 1) + ks ⟨t, ht⟩ := by
  let j : Fin m := ⟨t, ht⟩
  have h1 : Finset.univ.filter (fun i : Fin m => t ≤ i.val) =
      insert j (Finset.univ.filter (fun i : Fin m => t + 1 ≤ i.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j]; omega
  have hnot : j ∉ Finset.univ.filter (fun i : Fin m => t + 1 ≤ i.val) := by
    simp [j]
  unfold suffOdd
  rw [h1, Finset.sum_insert hnot, add_comm]

private lemma qx_mcycle_telescope {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) :
    ∀ t ≤ m,
      ((q - 2 : ℤ) * 2 ^ prefLen ks bs t * q ^ suffOdd ks t * x ⟨t % m, Nat.mod_lt _ hc.hm⟩) -
        ((q - 2 : ℤ) * q ^ qxMCycleN ks * x ⟨0, hc.hm⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < t),
        ((d * q ^ (qxMCycleA ks j + ks j) * 2 ^ (qxMCycleB ks bs j) : ℤ) -
         (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j + ks j) : ℤ)) := by
  intro t ht
  induction t with
  | zero =>
    simp [prefLen_zero, suffOdd_zero]
  | succ t ih =>
    have htm : t < m := by omega
    let j : Fin m := ⟨t, htm⟩
    have hpref := prefLen_succ ks bs htm
    have hsuff := suffOdd_eq_add ks htm
    have hblk : ((q - 2 : ℤ) * 2 ^ (ks j + bs j) * x ⟨(t + 1) % m, Nat.mod_lt _ hc.hm⟩) +
        (d * 2 ^ (ks j) : ℤ) =
        ((q - 2 : ℤ) * q ^ (ks j) * x j) + (d * q ^ (ks j) : ℤ) := by
      have hb := qx_mcycle_block_eq hc j
      have hbZ : (((q - 2) * 2 ^ (ks j + bs j) * x ⟨(t + 1) % m, Nat.mod_lt _ hc.hm⟩ +
          d * 2 ^ (ks j) : ℕ) : ℤ) =
          (((q - 2) * q ^ (ks j) * x j + d * q ^ (ks j) : ℕ) : ℤ) := by
        exact_mod_cast hb
      push_cast at hbZ
      rwa [Nat.cast_sub (show 2 ≤ q by have := hc.hq3; omega)] at hbZ
    have hscale :=
      congrArg (fun z : ℤ => z * (2 ^ prefLen ks bs t * q ^ suffOdd ks (t + 1) : ℤ)) hblk
    have hA_eq : qxMCycleA ks j = suffOdd ks (t + 1) := by
      unfold qxMCycleA suffOdd; congr 1
    have hB_eq : qxMCycleB ks bs j = prefLen ks bs t := by
      unfold qxMCycleB prefLen; congr 1
    have hstep :
        ((q - 2 : ℤ) * 2 ^ prefLen ks bs (t + 1) * q ^ suffOdd ks (t + 1) *
            x ⟨(t + 1) % m, Nat.mod_lt _ hc.hm⟩) -
        ((q - 2 : ℤ) * 2 ^ prefLen ks bs t * q ^ suffOdd ks t *
            x ⟨t % m, Nat.mod_lt _ hc.hm⟩) =
        (d * q ^ (qxMCycleA ks j + ks j) * 2 ^ (qxMCycleB ks bs j) : ℤ) -
        (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j + ks j) : ℤ) := by
      have hjmod : (⟨t % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = j := by
        ext; exact Nat.mod_eq_of_lt htm
      rw [hjmod, hpref, hsuff, hA_eq, hB_eq]
      rw [pow_add, pow_add, pow_add, pow_add]
      change ((q - 2 : ℤ) * (2 ^ prefLen ks bs t * (2 ^ ks j * 2 ^ bs j)) *
            q ^ suffOdd ks (t + 1) * x ⟨(t + 1) % m, Nat.mod_lt _ hc.hm⟩) -
          ((q - 2 : ℤ) * 2 ^ prefLen ks bs t * (q ^ suffOdd ks (t + 1) * q ^ ks j) * x j) =
          (d * (q ^ suffOdd ks (t + 1) * q ^ ks j) * 2 ^ prefLen ks bs t) -
          (d * q ^ suffOdd ks (t + 1) * (2 ^ prefLen ks bs t * 2 ^ ks j))
      rw [pow_add] at hscale
      linarith
    have hfilt : Finset.univ.filter (fun i : Fin m => i.val < t + 1) =
        insert j (Finset.univ.filter (fun i : Fin m => i.val < t)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]; omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin m => i.val < t) := by
      simp [j]
    rw [hfilt, Finset.sum_insert hnot]
    have hprev := ih (by omega)
    linarith

/-- Explicit algebraic form of the sum of `qxMCycleTuple`. -/
theorem qxMCycleTuple_sum_eq_expr {q d m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    (x ks bs : Fin m → ℕ) :
    ∑ i : Fin (2 * m + 2), qxMCycleTuple q d m hm x ks bs i =
      ((q - 2 : ℤ) * 2 ^ qxMCycleL ks bs * x ⟨0, hm⟩) -
      ((q - 2 : ℤ) * q ^ qxMCycleN ks * x ⟨0, hm⟩) -
      ∑ j : Fin m, (d * q ^ (qxMCycleA ks j + ks j) * 2 ^ (qxMCycleB ks bs j) : ℤ) +
      ∑ j : Fin m, (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j + ks j) : ℤ) := by
  let f : ℕ → ℤ := fun k =>
    if hk : k < 2 * m + 2 then qxMCycleTuple q d m hm x ks bs ⟨k, hk⟩ else 0
  have heq : ∑ i : Fin (2 * m + 2), qxMCycleTuple q d m hm x ks bs i =
      ∑ k ∈ Finset.range (2 * m + 2), f k := by
    have h1 := Fin.sum_univ_eq_sum_range f (2 * m + 2)
    have h2 : ∑ i : Fin (2 * m + 2), qxMCycleTuple q d m hm x ks bs i =
        ∑ i : Fin (2 * m + 2), f i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]; rw [ite_eq_left i.isLt]
    rw [h2, h1]
  rw [heq, show 2 * m + 2 = (2 + m) + m by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h01 : ∑ k ∈ Finset.range 2, f k =
      ((q - 2 : ℤ) * 2 ^ qxMCycleL ks bs * x ⟨0, hm⟩) -
      ((q - 2 : ℤ) * q ^ qxMCycleN ks * x ⟨0, hm⟩) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [f, qxMCycleTuple, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide,
      dite_eq_left (show 0 < 2 * m + 2 by omega),
      dite_eq_left (show 1 < 2 * m + 2 by omega)]
    push_cast
    rw [Nat.cast_sub hq2]
    ring
  have hmid : ∑ k ∈ Finset.range m, f (2 + k) =
      -∑ j : Fin m, (d * q ^ (qxMCycleA ks j + ks j) * 2 ^ (qxMCycleB ks bs j) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    dsimp [f]
    rw [dite_eq_left (show 2 + j.val < 2 * m + 2 by omega)]
    simp only [qxMCycleTuple, show 2 + j.val ≠ 0 by omega, show 2 + j.val ≠ 1 by omega,
      ↓reduceIte, show 2 + j.val < 2 + m by omega, ↓reduceDIte]
    have hfin : (⟨2 + j.val - 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rw [hfin]; push_cast; rfl
  have hlast : ∑ k ∈ Finset.range m, f (2 + m + k) =
      ∑ j : Fin m, (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j + ks j) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    dsimp [f]
    rw [dite_eq_left (show 2 + m + j.val < 2 * m + 2 by omega)]
    simp only [qxMCycleTuple, show 2 + m + j.val ≠ 0 by omega, show 2 + m + j.val ≠ 1 by omega,
      ↓reduceIte, show ¬ (2 + m + j.val < 2 + m) by omega, ↓reduceDIte]
    have hfin : (⟨2 + m + j.val - 2 - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rw [hfin]; push_cast; rfl
  rw [h01, hmid, hlast]; ring

/-- Exact `(2m + 2)`-term `S`-unit zero-sum identity for any `qx + d` `m`-cycle. -/
theorem qxMCycleTuple_sum_eq_zero {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) :
    ∑ i : Fin (2 * m + 2), qxMCycleTuple q d m hc.hm x ks bs i = 0 := by
  have htel := qx_mcycle_telescope hc m le_rfl
  have hmod : (⟨m % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = ⟨0, hc.hm⟩ := by ext; simp
  rw [prefLen_self, suffOdd_self, pow_zero, mul_one, hmod] at htel
  have hall : Finset.univ.filter (fun t : Fin m => t.val < m) = Finset.univ := by
    ext t; simp
  rw [hall, Finset.sum_sub_distrib] at htel
  rw [qxMCycleTuple_sum_eq_expr (by have := hc.hq3; omega) hc.hm x ks bs]
  linarith

/-- Exact `m`-cycle equation:
`(q - 2) * (2 ^ L - q ^ N) * x 0 = d * ∑ j, q ^ (A j) * 2 ^ (B j) * (q ^ (ks j) - 2 ^ (ks j))`. -/
theorem qx_mcycle_eq {q d m : ℕ} {x ks bs : Fin m → ℕ} (hc : IsQxMCycle q d m x ks bs) :
    ((q - 2) * (2 ^ qxMCycleL ks bs - q ^ qxMCycleN ks) * x ⟨0, hc.hm⟩ : ℤ) =
      ∑ j : Fin m,
        (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j) *
          ((q : ℤ) ^ (ks j) - (2 : ℤ) ^ (ks j))) := by
  have htel := qx_mcycle_telescope hc m le_rfl
  have hmod : (⟨m % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = ⟨0, hc.hm⟩ := by ext; simp
  rw [prefLen_self, suffOdd_self, pow_zero, mul_one, hmod] at htel
  have hall : Finset.univ.filter (fun t : Fin m => t.val < m) = Finset.univ := by
    ext t; simp
  rw [hall] at htel
  have hsum_eq :
      ∑ j : Fin m,
        ((d * q ^ (qxMCycleA ks j + ks j) * 2 ^ (qxMCycleB ks bs j) : ℤ) -
         (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j + ks j) : ℤ)) =
      ∑ j : Fin m,
        (d * q ^ (qxMCycleA ks j) * 2 ^ (qxMCycleB ks bs j) *
          ((q : ℤ) ^ (ks j) - (2 : ℤ) ^ (ks j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]; ring
  rw [hsum_eq] at htel
  linarith

/-- Every entry of `qxMCycleTuple` is strictly nonzero. -/
theorem qxMCycleTuple_ne_zero {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) (i : Fin (2 * m + 2)) :
    qxMCycleTuple q d m hc.hm x ks bs i ≠ 0 := by
  have hd_pos : 0 < d := by have := hc.hd_odd; omega
  have hqm2_pos : 0 < q - 2 := by have := hc.hq3; omega
  have hq_pos : 0 < q := by have := hc.hq3; omega
  have hx0_pos : 0 < x ⟨0, hc.hm⟩ := hc.hx ⟨0, hc.hm⟩
  unfold qxMCycleTuple
  split_ifs with h0 h1 h2
  · exact_mod_cast (Nat.mul_pos (Nat.mul_pos hqm2_pos (by positivity)) hx0_pos).ne'
  · have : 0 < (q - 2) * q ^ qxMCycleN ks * x ⟨0, hc.hm⟩ :=
      Nat.mul_pos (Nat.mul_pos hqm2_pos (by positivity)) hx0_pos
    omega
  · have : 0 < d * q ^ (qxMCycleA ks ⟨i.val - 2, by omega⟩ + ks ⟨i.val - 2, by omega⟩) *
        2 ^ (qxMCycleB ks bs ⟨i.val - 2, by omega⟩) := by positivity
    omega
  · exact_mod_cast (by positivity :
      0 < d * q ^ (qxMCycleA ks ⟨i.val - 2 - m, by omega⟩) *
        2 ^ (qxMCycleB ks bs ⟨i.val - 2 - m, by omega⟩ +
          ks ⟨i.val - 2 - m, by omega⟩)).ne'

/-! ## 4. Kernel-Verified Regression Witnesses (Zero `native_decide`) -/

/-- `3x+1`: trivial 1-circuit `[1]` (`n = 1, b = 1`). -/
theorem collatz_trivial_one_circuit : IsQxOneCircuit 3 1 1 1 1 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have hj0 : j = 0 := by omega
    rw [hj0]; decide
  even_steps j hj := by
    have hj0 : j = 0 := by omega
    rw [hj0]; decide
  period := by decide

/-- `3x+5`: 1-circuit `[1]` (`n = 1, b = 2`). -/
theorem three_x_plus_five_one_circuit_1 : IsQxOneCircuit 3 5 1 1 2 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have hj0 : j = 0 := by omega
    rw [hj0]; decide
  even_steps j hj := by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  period := by decide

/-- `3x+5`: 1-circuit `[5]` (`n = 1, b = 1`). -/
theorem three_x_plus_five_one_circuit_5 : IsQxOneCircuit 3 5 5 1 1 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have hj0 : j = 0 := by omega
    rw [hj0]; decide
  even_steps j hj := by
    have hj0 : j = 0 := by omega
    rw [hj0]; decide
  period := by decide

/-- `3x+5`: 1-circuit `[19, 31, 49]` (`n = 3, b = 2`). -/
theorem three_x_plus_five_one_circuit_19 : IsQxOneCircuit 3 5 19 3 2 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  even_steps j hj := by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  period := by decide

/-- `5x+1`: 1-circuit `[1, 3]` (`n = 2, b = 3`). -/
theorem five_x_plus_one_one_circuit_1 : IsQxOneCircuit 5 1 1 2 3 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  even_steps j hj := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  period := by decide

/-- `5x+1`: 1-circuit `[13, 33, 83]` (`n = 3, b = 4`). -/
theorem five_x_plus_one_one_circuit_13 : IsQxOneCircuit 5 1 13 3 4 where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hx := by decide
  hn := by decide
  hb := by decide
  odd_steps j hj := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  even_steps j hj := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  period := by decide

/-- `5x+1`: 2-cycle `[17, 43, 27]` (`m = 2, k = [2, 1], b = [2, 2]`). -/
def fiveXOneTwoCycleX : Fin 2 → ℕ | ⟨0, _⟩ => 17 | ⟨1, _⟩ => 27
def fiveXOneTwoCycleK : Fin 2 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
def fiveXOneTwoCycleB : Fin 2 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2

theorem five_x_plus_one_two_cycle_17 :
    IsQxMCycle 5 1 2 fiveXOneTwoCycleX fiveXOneTwoCycleK fiveXOneTwoCycleB where
  hq3 := by decide
  hq_odd := by decide
  hd_odd := by decide
  hcop := by decide
  hm := by decide
  hx i := by fin_cases i <;> decide
  hk i := by fin_cases i <;> decide
  hb i := by fin_cases i <;> decide
  odd_steps i j hj := by
    fin_cases i
    · have : j = 0 ∨ j = 1 := by simp [fiveXOneTwoCycleK] at hj; omega
      rcases this with rfl | rfl <;> decide
    · have hj0 : j = 0 := by simp [fiveXOneTwoCycleK] at hj; omega
      rw [hj0]; decide
  even_steps i j hj := by
    fin_cases i
    · have : j = 0 ∨ j = 1 := by simp [fiveXOneTwoCycleB] at hj; omega
      rcases this with rfl | rfl <;> decide
    · have : j = 0 ∨ j = 1 := by simp [fiveXOneTwoCycleB] at hj; omega
      rcases this with rfl | rfl <;> decide
  transition i := by fin_cases i <;> decide

end CollatzLab.ConditionalABC.Core
