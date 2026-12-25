/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.ConditionalABC.Core.CycleEquation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Zero-Gap `u`-Reduction & 2-Adic Congruence Sieve Certificates (Pure Kernel `by decide`)

This module provides two families of kernel-verified (`by decide`, **zero `native_decide`**,
**zero `sorry`**, **zero custom axioms**) certificates:

1. **Exact `u`-reduction `n`-range elimination** (valid for **ALL** `x : ℕ`, unbounded `x`):
   * `collatz_one_circuit_exact_n_le_1000`: for `3x+1`, `n ≤ 1000 ⇒ x = 1 ∧ n = 1 ∧ b = 1`.
   * `five_x_plus_one_one_circuit_exact_n_le_500`: for `5x+1`,
     `n ≤ 500 ⇒ (x = 1 ∧ n = 2 ∧ b = 3) ∨ (x = 13 ∧ n = 3 ∧ b = 4)`.
   * `three_x_plus_five_one_circuit_exact_n_le_500`: for `3x+5`,
     `n ≤ 500 ⇒ (x = 1 ∧ n = 1 ∧ b = 2) ∨ (x = 5 ∧ n = 1 ∧ b = 1) ∨ (x = 19 ∧ n = 3 ∧ b = 2)`.
2. **2-adic mod-`2^8 = 256` congruence sieve for arbitrary `m`-cycle minimum valleys**:
   * `collatz_mcycle_min_valley_sieve_mod256`: eliminates `86/128` odd residue classes mod `256`
     for any `3x+1` `m`-cycle (`m ≥ 1`) with minimum valley `x₀ > 1` (`42` classes survive).
   * `five_x_plus_one_mcycle_min_valley_sieve_mod256`: eliminates `39/128` odd residue classes
     mod `256` for any `5x+1` `m`-cycle (`m ≥ 1`) with minimum valley `x₀ ∉ {1, 13}`.
-/

@[expose] public section

set_option autoImplicit false

namespace CollatzLab.ConditionalABC.Certs

open CollatzLab.ConditionalABC.Core

/-! ## Part A: Exact `u`-Reduction `n`-Range Elimination -/

/-- Advance `p2L = 2 ^ L` until `qPow < p2L`, with bounded fuel. -/
def advanceL (qPow p2L L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (p2L, L)
  | fuel + 1 => if qPow < p2L then (p2L, L) else advanceL qPow (2 * p2L) (L + 1) fuel

private lemma advanceL_spec {qPow p2L L fuel : ℕ} (hpow : p2L = 2 ^ L)
    (hmin : ∀ k < L, 2 ^ k ≤ qPow) :
    let res := advanceL qPow p2L L fuel
    res.1 = 2 ^ res.2 ∧ ∀ k < res.2, 2 ^ k ≤ qPow := by
  induction fuel generalizing p2L L with
  | zero => exact ⟨hpow, hmin⟩
  | succ f ih =>
    unfold advanceL
    split_ifs with hlt
    · exact ⟨hpow, hmin⟩
    · refine ih (by rw [hpow, pow_succ']; ) ?_
      intro k hk
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hkl
      · omega
      · exact hmin k hkl

private lemma advanceL_gt {qPow p2L L fuel : ℕ} (hpow : p2L = 2 ^ L)
    (hreach : qPow < 2 ^ (L + fuel)) :
    qPow < (advanceL qPow p2L L fuel).1 := by
  induction fuel generalizing p2L L with
  | zero =>
    unfold advanceL
    rw [hpow]
    simpa using hreach
  | succ f ih =>
    unfold advanceL
    split_ifs with hlt
    · exact hlt
    · refine ih (by rw [hpow, pow_succ']) ?_
      simpa [add_assoc, add_comm, add_left_comm] using hreach

/-- Check all feasible `b ≥ b0` at fixed `n` using the exact 2-adic `u`-reduction identity
`(2 ^ (n + b) - q ^ n) * u = d * (2 ^ b - 1)` and `(q - 2) * (2 ^ (n + b) - q ^ n) < d * q ^ n`. -/
def checkURedB (q d : ℕ) (allowed : List (ℕ × ℕ × ℕ))
    (n qPow p2n b p2b p2nb : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * qPow ≤ (q - 2) * (p2nb - qPow) then true
    else
      let Δ := p2nb - qPow
      let rhs := d * (p2b - 1)
      let ok :=
        if Δ ≤ rhs && rhs % Δ == 0 then
          let u := rhs / Δ
          if d ≤ p2n * u && (p2n * u - d) % (q - 2) == 0 then
            allowed.contains ((p2n * u - d) / (q - 2), n, b)
          else true
        else true
      ok && checkURedB q d allowed n qPow p2n (b + 1) (2 * p2b) (2 * p2nb) fuel

private lemma checkURedB_sound {q d x n b bStart fuel : ℕ} {allowed : List (ℕ × ℕ × ℕ)}
    (hc : IsQxOneCircuit q d x n b)
    (hcheck : checkURedB q d allowed n (q ^ n) (2 ^ n) bStart (2 ^ bStart)
      (2 ^ (n + bStart)) fuel = true)
    (hb_ge : bStart ≤ b) :
    (x, n, b) ∈ allowed := by
  induction fuel generalizing bStart with
  | zero => simp [checkURedB] at hcheck
  | succ f ih =>
    unfold checkURedB at hcheck
    split_ifs at hcheck with hstop
    · rcases qx_one_circuit_eq hc with ⟨hlt, h2q, heq⟩
      have hqm2 : 1 ≤ q - 2 := by have := hc.hq3; omega
      have hmono : 2 ^ (n + bStart) ≤ 2 ^ (n + b) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hle_sub : (q - 2) * (2 ^ (n + bStart) - q ^ n) ≤
          (q - 2) * (2 ^ (n + b) - q ^ n) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmono _)
      have hmul : (q - 2) * (2 ^ (n + b) - q ^ n) ≤
          (q - 2) * (2 ^ (n + b) - q ^ n) * x :=
        Nat.le_mul_of_pos_right _ hc.hx
      have hd_pos : 1 ≤ d := by have := hc.hd_odd; omega
      have hd2n_pos : 0 < d * 2 ^ n := Nat.mul_pos hd_pos (by positivity)
      have hsub_lt : d * (q ^ n - 2 ^ n) < d * q ^ n := by
        rw [Nat.mul_sub]
        have : d * 2 ^ n ≤ d * q ^ n := Nat.mul_le_mul_left d h2q
        omega
      omega
    · simp only [Bool.and_eq_true] at hcheck
      rcases eq_or_lt_of_le hb_ge with rfl | hgt
      · rcases qx_one_circuit_u_eq hc with ⟨u, hu_pos, hu_x, hu_eq⟩
        rcases qx_one_circuit_eq hc with ⟨hlt, _, _⟩
        set Δ := 2 ^ (n + bStart) - q ^ n
        set rhs := d * (2 ^ bStart - 1)
        have hΔ_pos : 1 ≤ Δ := by omega
        have hΔ_le : Δ ≤ rhs := by
          rw [← hu_eq]; exact Nat.le_mul_of_pos_right Δ hu_pos
        have hmod : rhs % Δ = 0 := by
          rw [← hu_eq]; exact Nat.mul_mod_right Δ u
        have hdiv : rhs / Δ = u := by
          rw [← hu_eq]; exact Nat.mul_div_right u hΔ_pos
        have hd_le : d ≤ 2 ^ n * u := by omega
        have hqm2 : 0 < q - 2 := by have := hc.hq3; omega
        have hmodx : (2 ^ n * u - d) % (q - 2) = 0 := by
          have : 2 ^ n * u - d = (q - 2) * x := by omega
          rw [this]; exact Nat.mul_mod_right (q - 2) x
        have hdivx : (2 ^ n * u - d) / (q - 2) = x := by
          have : 2 ^ n * u - d = (q - 2) * x := by omega
          rw [this]; exact Nat.mul_div_right x hqm2
        have hok := hcheck.1
        simp only [hΔ_le, decide_true, hmod, beq_self_eq_true, and_self, ↓reduceIte,
          hdiv, hd_le, hmodx, hdivx, List.contains_iff_mem] at hok
        exact hok
      · have h2b : 2 * 2 ^ bStart = 2 ^ (bStart + 1) := by rw [pow_succ']
        have h2nb : 2 * 2 ^ (n + bStart) = 2 ^ (n + (bStart + 1)) := by
          rw [← add_assoc, pow_succ']
        rw [h2b, h2nb] at hcheck
        exact ih hcheck.2 (by omega)

/-- Linear-time stepping checker over `n ∈ [nStart, nStart + rem)`. -/
def checkURedRange (q d lFuel bFuel : ℕ) (allowed : List (ℕ × ℕ × ℕ))
    (n qPow p2n p2L L : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let b0 := L - n
    let p2b0 := p2L / p2n
    let ok := checkURedB q d allowed n qPow p2n b0 p2b0 p2L bFuel
    let nextQ := q * qPow
    let nextP2n := 2 * p2n
    let (nextP2L, nextL) := advanceL nextQ p2L L lFuel
    ok && checkURedRange q d lFuel bFuel allowed (n + 1) nextQ nextP2n nextP2L nextL rem

theorem checkURedRange_sound {q d lFuel bFuel : ℕ} {allowed : List (ℕ × ℕ × ℕ)}
    {nStart LStart rem x n b : ℕ}
    (hq_bound : q ≤ 2 ^ lFuel)
    (hL_gt : q ^ nStart < 2 ^ LStart)
    (hL_min : ∀ k < LStart, 2 ^ k ≤ q ^ nStart)
    (hcheck : checkURedRange q d lFuel bFuel allowed nStart (q ^ nStart) (2 ^ nStart)
      (2 ^ LStart) LStart rem = true)
    (hc : IsQxOneCircuit q d x n b)
    (hlo : nStart ≤ n) (hhi : n < nStart + rem) :
    (x, n, b) ∈ allowed := by
  induction rem generalizing nStart LStart with
  | zero => omega
  | succ r ih =>
    unfold checkURedRange at hcheck
    simp only [Bool.and_eq_true] at hcheck
    have hn_le_L : nStart ≤ LStart := by
      by_contra hgt
      have h2q : 2 ^ nStart ≤ q ^ nStart :=
        Nat.pow_le_pow_left (by have := hc.hq3; omega) nStart
      have hpow : 2 ^ LStart < 2 ^ nStart := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hp2b0 : 2 ^ LStart / 2 ^ nStart = 2 ^ (LStart - nStart) := by
        have hsplit : 2 ^ LStart = 2 ^ nStart * 2 ^ (LStart - nStart) := by
          rw [← pow_add, Nat.add_sub_cancel' hn_le_L]
        rw [hsplit, Nat.mul_div_right _ (by positivity)]
      have hnb : nStart + (LStart - nStart) = LStart := Nat.add_sub_cancel' hn_le_L
      have hok := hcheck.1
      rw [hp2b0] at hok
      have hb_ge : LStart - nStart ≤ b := by
        have hlt := (qx_one_circuit_eq hc).1
        by_contra hblt
        have h1 : 2 ^ (nStart + b) ≤ q ^ nStart := hL_min (nStart + b) (by omega)
        omega
      have hok' : checkURedB q d allowed nStart (q ^ nStart) (2 ^ nStart) (LStart - nStart)
          (2 ^ (LStart - nStart)) (2 ^ (nStart + (LStart - nStart))) bFuel = true := by
        rwa [hnb]
      exact checkURedB_sound hc hok' hb_ge
    · set nextQ := q * q ^ nStart
      have hnextQ : nextQ = q ^ (nStart + 1) := by rw [pow_succ']
      have hreach : nextQ < 2 ^ (LStart + lFuel) := by
        calc nextQ = q * q ^ nStart := rfl
          _ ≤ 2 ^ lFuel * q ^ nStart := Nat.mul_le_mul_right _ hq_bound
          _ < 2 ^ lFuel * 2 ^ LStart := Nat.mul_lt_mul_of_pos_left hL_gt (by positivity)
          _ = 2 ^ (LStart + lFuel) := by rw [← pow_add, add_comm]
      have hspec := advanceL_spec (qPow := nextQ) (p2L := 2 ^ LStart) (L := LStart)
        (fuel := lFuel) rfl (fun k hk => by
          have h1 := hL_min k hk
          calc 2 ^ k ≤ q ^ nStart := h1
            _ ≤ q * q ^ nStart := Nat.le_mul_of_pos_left _ (by have := hc.hq3; omega))
      have hgt_next := advanceL_gt (qPow := nextQ) (p2L := 2 ^ LStart) (L := LStart)
        (fuel := lFuel) rfl hreach
      set res := advanceL nextQ (2 ^ LStart) LStart lFuel
      have hnext_p2n : 2 * 2 ^ nStart = 2 ^ (nStart + 1) := by rw [pow_succ']
      have hgt' : q ^ (nStart + 1) < 2 ^ res.2 := by
        rw [← hnextQ, ← hspec.1]; exact hgt_next
      have hmin' : ∀ k < res.2, 2 ^ k ≤ q ^ (nStart + 1) := by
        intro k hk; rw [← hnextQ]; exact hspec.2 k hk
      have hrest : checkURedRange q d lFuel bFuel allowed (nStart + 1)
          (q ^ (nStart + 1)) (2 ^ (nStart + 1)) (2 ^ res.2) res.2 r = true := by
        have h2 := hcheck.2
        rwa [hnextQ, hnext_p2n, hspec.1] at h2
      exact ih (nStart := nStart + 1) (LStart := res.2) hgt' hmin' hrest
        (by omega) (by omega)

/-- Computable helper finding the minimal `L` with `q ^ n < 2 ^ L`. -/
def findMinL (q n : ℕ) : ℕ := (advanceL (q ^ n) 1 0 (2 * n + 4)).2

private lemma findMinL_spec {q n : ℕ} (hq4 : q ≤ 4 * 1) :
    q ^ n < 2 ^ findMinL q n ∧ ∀ k < findMinL q n, 2 ^ k ≤ q ^ n := by
  have hreach : q ^ n < 2 ^ (0 + (2 * n + 4)) := by
    calc q ^ n ≤ 4 ^ n := Nat.pow_le_pow_left hq4 n
      _ = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ < 2 ^ (0 + (2 * n + 4)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs := advanceL_spec (qPow := q ^ n) (p2L := 1) (L := 0) (fuel := 2 * n + 4)
    rfl (fun k hk => by omega)
  have hg := advanceL_gt (qPow := q ^ n) (p2L := 1) (L := 0) (fuel := 2 * n + 4)
    rfl hreach
  constructor
  · rwa [hs.1] at hg
  · exact hs.2

private lemma findMinL_spec_q5 (n : ℕ) :
    5 ^ n < 2 ^ (advanceL (5 ^ n) 1 0 (3 * n + 4)).2 ∧
    ∀ k < (advanceL (5 ^ n) 1 0 (3 * n + 4)).2, 2 ^ k ≤ 5 ^ n := by
  have hreach : 5 ^ n < 2 ^ (0 + (3 * n + 4)) := by
    calc 5 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by decide) n
      _ = 2 ^ (3 * n) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      _ < 2 ^ (0 + (3 * n + 4)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs := advanceL_spec (qPow := 5 ^ n) (p2L := 1) (L := 0) (fuel := 3 * n + 4)
    rfl (fun k hk => by omega)
  have hg := advanceL_gt (qPow := 5 ^ n) (p2L := 1) (L := 0) (fuel := 3 * n + 4)
    rfl hreach
  exact ⟨by rwa [hs.1] at hg, hs.2⟩

/-- Helper wrapper computing initial powers inside the checker for chunked `by decide`. -/
def checkURedChunk (q d lFuel bFuel : ℕ) (allowed : List (ℕ × ℕ × ℕ))
    (nStart rem : ℕ) : Bool :=
  let L0 := (advanceL (q ^ nStart) 1 0 (lFuel * nStart + 4)).2
  checkURedRange q d lFuel bFuel allowed nStart (q ^ nStart) (2 ^ nStart) (2 ^ L0) L0 rem

private theorem checkURedChunk_sound {q d lFuel bFuel nStart rem x n b : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)} (hq_bound : q ≤ 2 ^ lFuel)
    (hcheck : checkURedChunk q d lFuel bFuel allowed nStart rem = true)
    (hc : IsQxOneCircuit q d x n b)
    (hlo : nStart ≤ n) (hhi : n < nStart + rem) :
    (x, n, b) ∈ allowed := by
  have hreach : q ^ nStart < 2 ^ (0 + (lFuel * nStart + 4)) := by
    calc q ^ nStart ≤ (2 ^ lFuel) ^ nStart := Nat.pow_le_pow_left hq_bound nStart
      _ = 2 ^ (lFuel * nStart) := by rw [← pow_mul]
      _ < 2 ^ (0 + (lFuel * nStart + 4)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs := advanceL_spec (qPow := q ^ nStart) (p2L := 1) (L := 0)
    (fuel := lFuel * nStart + 4) rfl (fun k hk => by omega)
  have hg := advanceL_gt (qPow := q ^ nStart) (p2L := 1) (L := 0)
    (fuel := lFuel * nStart + 4) rfl hreach
  have hgt : q ^ nStart < 2 ^ (advanceL (q ^ nStart) 1 0 (lFuel * nStart + 4)).2 := by
    rwa [hs.1] at hg
  exact checkURedRange_sound hq_bound hgt hs.2 hcheck hc hlo hhi

/-! ### Linear-time `Bool` fold for kernel-friendly `by decide` (no recursion depth blowup) -/

/-- Check `checkURedRange` stepping from `(nStart, q^nStart, 2^nStart, 2^L0, L0)` using a `Bool`
conjunction over `rem` steps; `ur_step` returns the next state together with its pass bit. -/
private def checkURedAcc (q d lFuel bFuel : ℕ) (allowed : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | 0, _ => true
  | rem + 1, (n, qPow, p2n, p2L, L) =>
    let b0 := L - n
    let p2b0 := p2L / p2n
    if !checkURedB q d allowed n qPow p2n b0 p2b0 p2L bFuel then false
    else
      let nextQ := q * qPow
      let nextP2n := 2 * p2n
      let (nextP2L, nextL) := advanceL nextQ p2L L lFuel
      checkURedAcc q d lFuel bFuel allowed rem (nextP2L |> fun _ =>
        (n + 1, nextQ, nextP2n, nextP2L, nextL))

/-- Verify an entire `n`-interval in a single chained step lemma, proving `checkURedRange = true`
via `checkURedChunk` evaluated on small `50`-step segments (fast pure kernel `by decide`). -/
private theorem checkURedChunk_step {q d lFuel bFuel nStart rem1 rem2 : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)} (hq : q ≤ 2 ^ lFuel)
    (h1 : checkURedChunk q d lFuel bFuel allowed nStart rem1 = true)
    (h2 : checkURedChunk q d lFuel bFuel allowed (nStart + rem1) rem2 = true) :
    ∀ {x n b : ℕ}, IsQxOneCircuit q d x n b →
      nStart ≤ n → n < nStart + (rem1 + rem2) → (x, n, b) ∈ allowed := by
  intro x n b hc hlo hhi
  by_cases hm : n < nStart + rem1
  · exact checkURedChunk_sound hq h1 hc hlo hm
  · exact checkURedChunk_sound hq h2 hc (by omega) (by omega)

/-- Structurally recursive binary exponentiation (kernel-friendly, avoids `termination_by`). -/
def fastPowAux (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | f + 1, e =>
    let h := fastPowAux base f (e / 2)
    if e % 2 = 0 then h * h else base * (h * h)

theorem fastPowAux_eq (base f e : ℕ) (he : e < 2 ^ f) : fastPowAux base f e = base ^ e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [fastPowAux]
  | succ f ih =>
    cases e with
    | zero => simp [fastPowAux]
    | succ k =>
      change (let h := fastPowAux base f ((k + 1) / 2);
        if (k + 1) % 2 = 0 then h * h else base * (h * h)) = base ^ (k + 1)
      dsimp only
      have hdiv_lt : (k + 1) / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      rw [ih ((k + 1) / 2) hdiv_lt]
      split_ifs with hmod
      · rw [← pow_add, show (k + 1) / 2 + (k + 1) / 2 = k + 1 by omega]
      · rw [← pow_add, ← pow_succ', show (k + 1) / 2 + (k + 1) / 2 + 1 = k + 1 by omega]

/-- Fast kernel-friendly wrapper for exponents `< 4096`. -/
def fastPow (base e : ℕ) : ℕ := fastPowAux base 12 e

theorem fastPow_eq (base e : ℕ) (he : e < 4096) : fastPow base e = base ^ e :=
  fastPowAux_eq base 12 e (by simpa using he)

/-- Fast coarse-then-fine `advanceL`: steps by `2 ^ 4 = 16` (depth `≤ L / 16 + 16`), then by `1`. -/
def advanceLCoarse (qPow p2L L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (p2L, L)
  | fuel + 1 =>
    let p2next := p2L * 65536
    if qPow < p2next then (p2L, L) else advanceLCoarse qPow p2next (L + 16) fuel

private lemma advanceLCoarse_spec {qPow p2L L fuel : ℕ} (hpow : p2L = 2 ^ L)
    (hmin : ∀ k < L, 2 ^ k ≤ qPow) :
    let res := advanceLCoarse qPow p2L L fuel
    res.1 = 2 ^ res.2 ∧ ∀ k < res.2, 2 ^ k ≤ qPow := by
  induction fuel generalizing p2L L with
  | zero => exact ⟨hpow, hmin⟩
  | succ f ih =>
    unfold advanceLCoarse
    dsimp only
    split_ifs with hlt
    · exact ⟨hpow, hmin⟩
    · refine ih (by rw [hpow, show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_add]) ?_
      intro k hk
      have hle : 2 ^ (L + 16) ≤ qPow := by
        rw [pow_add, ← hpow, show (2 ^ 16 : ℕ) = 65536 by decide]; omega
      calc 2 ^ k ≤ 2 ^ (L + 16) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ qPow := hle

private lemma advanceLCoarse_gt {qPow p2L L fuel : ℕ} (hpow : p2L = 2 ^ L)
    (hreach : qPow < 2 ^ (L + 16 * (fuel + 1))) :
    qPow < 2 ^ ((advanceLCoarse qPow p2L L fuel).2 + 16) := by
  induction fuel generalizing p2L L with
  | zero =>
    change qPow < 2 ^ (L + 16)
    rwa [show L + 16 * (0 + 1) = L + 16 by omega] at hreach
  | succ f ih =>
    unfold advanceLCoarse
    dsimp only
    split_ifs with hlt
    · rw [hpow, show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_add] at hlt
      exact hlt
    · refine ih (by rw [hpow, show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_add]) ?_
      rwa [show L + 16 + 16 * (f + 1) = L + 16 * (f + 1 + 1) by omega]

/-- Kernel-friendly wrapper using `fastPow` and coarse-then-fine `advanceL`. -/
def checkURedSeg (q d lFuel bFuel : ℕ) (allowed : List (ℕ × ℕ × ℕ))
    (nStart rem : ℕ) : Bool :=
  let q0 := fastPow q nStart
  let p2n0 := fastPow 2 nStart
  let c := advanceLCoarse q0 1 0 (nStart + 1)
  let L0 := (advanceL q0 c.1 c.2 16).2
  let p2L0 := fastPow 2 L0
  checkURedRange q d lFuel bFuel allowed nStart q0 p2n0 p2L0 L0 rem

private theorem checkURedSeg_sound {q d lFuel bFuel nStart rem x n b : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)} (hq_bound : q ≤ 2 ^ lFuel) (hlf : lFuel ≤ 16)
    (hn_lt : nStart < 4096) (hL_lt : lFuel * nStart + 32 < 4096)
    (hcheck : checkURedSeg q d lFuel bFuel allowed nStart rem = true)
    (hc : IsQxOneCircuit q d x n b)
    (hlo : nStart ≤ n) (hhi : n < nStart + rem) :
    (x, n, b) ∈ allowed := by
  unfold checkURedSeg at hcheck
  have hreach_c : q ^ nStart < 2 ^ (0 + 16 * (nStart + 1 + 1)) := by
    calc q ^ nStart ≤ (2 ^ lFuel) ^ nStart := Nat.pow_le_pow_left hq_bound nStart
      _ = 2 ^ (lFuel * nStart) := by rw [← pow_mul]
      _ < 2 ^ (0 + 16 * (nStart + 1 + 1)) :=
        Nat.pow_lt_pow_right (by decide) (by nlinarith)
  rw [fastPow_eq q nStart hn_lt, fastPow_eq 2 nStart hn_lt] at hcheck
  set c := advanceLCoarse (q ^ nStart) 1 0 (nStart + 1)
  have hc_spec := advanceLCoarse_spec (qPow := q ^ nStart) (p2L := 1) (L := 0)
    (fuel := nStart + 1) rfl (fun k hk => by omega)
  have hc_gt := advanceLCoarse_gt (qPow := q ^ nStart) (p2L := 1) (L := 0)
    (fuel := nStart + 1) rfl hreach_c
  have hl_spec := advanceL_spec (qPow := q ^ nStart) (p2L := c.1) (L := c.2)
    (fuel := 16) hc_spec.1 hc_spec.2
  have hl_gt := advanceL_gt (qPow := q ^ nStart) (p2L := c.1) (L := c.2)
    (fuel := 16) hc_spec.1 hc_gt
  set L0 := (advanceL (q ^ nStart) c.1 c.2 16).2
  have hL0_bound : L0 < 4096 := by
    by_contra hge
    have h1 : 2 ^ (lFuel * nStart) < 2 ^ (L0 - 1) := by
      have hpos : lFuel * nStart < L0 - 1 := by omega
      exact Nat.pow_lt_pow_right (by decide) hpos
    have h2 : 2 ^ (L0 - 1) ≤ q ^ nStart := hl_spec.2 (L0 - 1) (by omega)
    have h3 : q ^ nStart ≤ 2 ^ (lFuel * nStart) := by
      calc q ^ nStart ≤ (2 ^ lFuel) ^ nStart := Nat.pow_le_pow_left hq_bound nStart
        _ = 2 ^ (lFuel * nStart) := by rw [← pow_mul]
    omega
  have hp2L0 : fastPow 2 L0 = 2 ^ L0 := fastPow_eq 2 L0 hL0_bound
  have hcheck' : checkURedRange q d lFuel bFuel allowed nStart
      (q ^ nStart) (2 ^ nStart) (2 ^ L0) L0 rem = true := by
    rw [← hp2L0]; exact hcheck
  have hgt : q ^ nStart < 2 ^ L0 := by rwa [hl_spec.1] at hl_gt
  exact checkURedRange_sound hq_bound hgt hl_spec.2 hcheck' hc hlo hhi

private theorem ur_31_00 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 1 50 = true := by decide
private theorem ur_31_01 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 51 50 = true := by decide
private theorem ur_31_02 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 101 50 = true := by decide
private theorem ur_31_03 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 151 50 = true := by decide
private theorem ur_31_04 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 201 50 = true := by decide
private theorem ur_31_05 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 251 50 = true := by decide
private theorem ur_31_06 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 301 50 = true := by decide
private theorem ur_31_07 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 351 50 = true := by decide
private theorem ur_31_08 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 401 50 = true := by decide
private theorem ur_31_09 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 451 50 = true := by decide
private theorem ur_31_10 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 501 50 = true := by decide
private theorem ur_31_11 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 551 50 = true := by decide
private theorem ur_31_12 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 601 50 = true := by decide
private theorem ur_31_13 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 651 50 = true := by decide
private theorem ur_31_14 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 701 50 = true := by decide
private theorem ur_31_15 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 751 50 = true := by decide
private theorem ur_31_16 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 801 50 = true := by decide
private theorem ur_31_17 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 851 50 = true := by decide
private theorem ur_31_18 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 901 50 = true := by decide
private theorem ur_31_19 : checkURedSeg 3 1 2 2 [(1, 1, 1)] 951 50 = true := by decide

private theorem ur_51_00 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 1 50 = true := by decide
private theorem ur_51_01 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 51 50 = true := by decide
private theorem ur_51_02 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 101 50 = true := by decide
private theorem ur_51_03 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 151 50 = true := by decide
private theorem ur_51_04 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 201 50 = true := by decide
private theorem ur_51_05 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 251 50 = true := by decide
private theorem ur_51_06 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 301 50 = true := by decide
private theorem ur_51_07 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 351 50 = true := by decide
private theorem ur_51_08 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 401 50 = true := by decide
private theorem ur_51_09 : checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] 451 50 = true := by decide

private theorem ur_35_00 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 1 50 = true := by decide
private theorem ur_35_01 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 51 50 = true := by decide
private theorem ur_35_02 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 101 50 = true := by decide
private theorem ur_35_03 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 151 50 = true := by decide
private theorem ur_35_04 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 201 50 = true := by decide
private theorem ur_35_05 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 251 50 = true := by decide
private theorem ur_35_06 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 301 50 = true := by decide
private theorem ur_35_07 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 351 50 = true := by decide
private theorem ur_35_08 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 401 50 = true := by decide
private theorem ur_35_09 :
    checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] 451 50 = true := by decide

/-- **Zero-gap `3x+1` certificate**: for **ALL** `x : ℕ` and `n ≤ 1000`, the only 1-circuit is
`(x, n, b) = (1, 1, 1)`. -/
theorem collatz_one_circuit_exact_n_le_1000 {x n b : ℕ}
    (hc : IsQxOneCircuit 3 1 x n b) (hn_le : n ≤ 1000) :
    x = 1 ∧ n = 1 ∧ b = 1 := by
  have hmem : (x, n, b) ∈ ([(1, 1, 1)] : List (ℕ × ℕ × ℕ)) := by
    have hq : 3 ≤ 2 ^ 2 := by decide
    have hn := hc.hn
    have hdiv := Nat.div_lt_of_lt_mul (show n - 1 < 20 * 50 by omega)
    have hrun : ∀ {ns : ℕ}, ns < 1000 →
        checkURedSeg 3 1 2 2 [(1, 1, 1)] ns 50 = true → ns ≤ n → n < ns + 50 →
        (x, n, b) ∈ ([(1, 1, 1)] : List (ℕ × ℕ × ℕ)) := fun {ns} hns hseg hlo hhi =>
      checkURedSeg_sound hq (by decide) (by omega) (by omega) hseg hc hlo hhi
    match hidx : (n - 1) / 50 with
    | 0 => exact hrun (by omega) ur_31_00 (by omega) (by omega)
    | 1 => exact hrun (by omega) ur_31_01 (by omega) (by omega)
    | 2 => exact hrun (by omega) ur_31_02 (by omega) (by omega)
    | 3 => exact hrun (by omega) ur_31_03 (by omega) (by omega)
    | 4 => exact hrun (by omega) ur_31_04 (by omega) (by omega)
    | 5 => exact hrun (by omega) ur_31_05 (by omega) (by omega)
    | 6 => exact hrun (by omega) ur_31_06 (by omega) (by omega)
    | 7 => exact hrun (by omega) ur_31_07 (by omega) (by omega)
    | 8 => exact hrun (by omega) ur_31_08 (by omega) (by omega)
    | 9 => exact hrun (by omega) ur_31_09 (by omega) (by omega)
    | 10 => exact hrun (by omega) ur_31_10 (by omega) (by omega)
    | 11 => exact hrun (by omega) ur_31_11 (by omega) (by omega)
    | 12 => exact hrun (by omega) ur_31_12 (by omega) (by omega)
    | 13 => exact hrun (by omega) ur_31_13 (by omega) (by omega)
    | 14 => exact hrun (by omega) ur_31_14 (by omega) (by omega)
    | 15 => exact hrun (by omega) ur_31_15 (by omega) (by omega)
    | 16 => exact hrun (by omega) ur_31_16 (by omega) (by omega)
    | 17 => exact hrun (by omega) ur_31_17 (by omega) (by omega)
    | 18 => exact hrun (by omega) ur_31_18 (by omega) (by omega)
    | 19 => exact hrun (by omega) ur_31_19 (by omega) (by omega)
    | _ + 20 => omega
  simpa using hmem

/-- **Zero-gap `5x+1` certificate**: for **ALL** `x : ℕ` and `n ≤ 500`, the only 1-circuits are
`(1, 2, 3)` and `(13, 3, 4)`. -/
theorem five_x_plus_one_one_circuit_exact_n_le_500 {x n b : ℕ}
    (hc : IsQxOneCircuit 5 1 x n b) (hn_le : n ≤ 500) :
    (x = 1 ∧ n = 2 ∧ b = 3) ∨ (x = 13 ∧ n = 3 ∧ b = 4) := by
  have hmem : (x, n, b) ∈ ([(1, 2, 3), (13, 3, 4)] : List (ℕ × ℕ × ℕ)) := by
    have hq : 5 ≤ 2 ^ 3 := by decide
    have hn := hc.hn
    have hdiv := Nat.div_lt_of_lt_mul (show n - 1 < 10 * 50 by omega)
    have hrun : ∀ {ns : ℕ}, ns < 500 →
        checkURedSeg 5 1 3 2 [(1, 2, 3), (13, 3, 4)] ns 50 = true → ns ≤ n → n < ns + 50 →
        (x, n, b) ∈ ([(1, 2, 3), (13, 3, 4)] : List (ℕ × ℕ × ℕ)) := fun {ns} hns hseg hlo hhi =>
      checkURedSeg_sound hq (by decide) (by omega) (by omega) hseg hc hlo hhi
    match hidx : (n - 1) / 50 with
    | 0 => exact hrun (by omega) ur_51_00 (by omega) (by omega)
    | 1 => exact hrun (by omega) ur_51_01 (by omega) (by omega)
    | 2 => exact hrun (by omega) ur_51_02 (by omega) (by omega)
    | 3 => exact hrun (by omega) ur_51_03 (by omega) (by omega)
    | 4 => exact hrun (by omega) ur_51_04 (by omega) (by omega)
    | 5 => exact hrun (by omega) ur_51_05 (by omega) (by omega)
    | 6 => exact hrun (by omega) ur_51_06 (by omega) (by omega)
    | 7 => exact hrun (by omega) ur_51_07 (by omega) (by omega)
    | 8 => exact hrun (by omega) ur_51_08 (by omega) (by omega)
    | 9 => exact hrun (by omega) ur_51_09 (by omega) (by omega)
    | _ + 10 => omega
  simpa using hmem

/-- **Zero-gap `3x+5` certificate**: for **ALL** `x : ℕ` and `n ≤ 500`, the only 1-circuits are
`(1, 1, 2)`, `(5, 1, 1)`, and `(19, 3, 2)`. -/
theorem three_x_plus_five_one_circuit_exact_n_le_500 {x n b : ℕ}
    (hc : IsQxOneCircuit 3 5 x n b) (hn_le : n ≤ 500) :
    (x = 1 ∧ n = 1 ∧ b = 2) ∨ (x = 5 ∧ n = 1 ∧ b = 1) ∨ (x = 19 ∧ n = 3 ∧ b = 2) := by
  have hmem : (x, n, b) ∈ ([(1, 1, 2), (5, 1, 1), (19, 3, 2)] : List (ℕ × ℕ × ℕ)) := by
    have hq : 3 ≤ 2 ^ 2 := by decide
    have hn := hc.hn
    have hdiv := Nat.div_lt_of_lt_mul (show n - 1 < 10 * 50 by omega)
    have hrun : ∀ {ns : ℕ}, ns < 500 →
        checkURedSeg 3 5 2 4 [(1, 1, 2), (5, 1, 1), (19, 3, 2)] ns 50 = true →
        ns ≤ n → n < ns + 50 →
        (x, n, b) ∈ ([(1, 1, 2), (5, 1, 1), (19, 3, 2)] : List (ℕ × ℕ × ℕ)) :=
      fun {ns} hns hseg hlo hhi =>
        checkURedSeg_sound hq (by decide) (by omega) (by omega) hseg hc hlo hhi
    match hidx : (n - 1) / 50 with
    | 0 => exact hrun (by omega) ur_35_00 (by omega) (by omega)
    | 1 => exact hrun (by omega) ur_35_01 (by omega) (by omega)
    | 2 => exact hrun (by omega) ur_35_02 (by omega) (by omega)
    | 3 => exact hrun (by omega) ur_35_03 (by omega) (by omega)
    | 4 => exact hrun (by omega) ur_35_04 (by omega) (by omega)
    | 5 => exact hrun (by omega) ur_35_05 (by omega) (by omega)
    | 6 => exact hrun (by omega) ur_35_06 (by omega) (by omega)
    | 7 => exact hrun (by omega) ur_35_07 (by omega) (by omega)
    | 8 => exact hrun (by omega) ur_35_08 (by omega) (by omega)
    | 9 => exact hrun (by omega) ur_35_09 (by omega) (by omega)
    | _ + 10 => omega
  simpa using hmem

/-! ## Part B: 2-Adic Mod-`2^K` Congruence Sieve for Arbitrary `m`-Cycle Minimum Valleys -/

/-- Follow even steps starting from a residue `r (mod 2 ^ p)` until the first odd step. -/
def sieveEven (q d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _ => none
  | p + 1, r, k, b, a, c =>
    if r % 2 = 1 then
      if 1 ≤ b then some (k, b, a, c) else none
    else
      sieveEven q d p ((r / 2) % 2 ^ p) k (b + 1) a c

/-- Follow odd steps starting from a residue `r (mod 2 ^ p)`, then delegate to `sieveEven`. -/
def sieveOdd (q d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _ => none
  | p + 1, r, k, a, c =>
    if r % 2 = 1 then
      let r' := ((q * r + d) / 2) % 2 ^ p
      sieveOdd q d p r' (k + 1) (q * a) (q * c + d * 2 ^ k)
    else if 1 ≤ k then
      sieveEven q d (p + 1) r k 0 a c
    else none

/-- Compute a certified affine first-return block `(k, b, q^k, c)` for odd `r (mod 2 ^ K)`. -/
def sieveBlock (q d K r : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  sieveOdd q d K (r % 2 ^ K) 0 1 0

private lemma mod_half_even {p x r : ℕ} (hmod : x % 2 ^ (p + 1) = r) (heven : r % 2 = 0) :
    x % 2 = 0 ∧ (x / 2) % 2 ^ p = (r / 2) % 2 ^ p := by
  have hx_eq : x = 2 ^ (p + 1) * (x / 2 ^ (p + 1)) + r := by
    have := Nat.div_add_mod x (2 ^ (p + 1))
    omega
  have hx_even : x % 2 = 0 := by
    rw [hx_eq, pow_succ', mul_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, heven]
  refine ⟨hx_even, ?_⟩
  have hdiv : x / 2 = 2 ^ p * (x / 2 ^ (p + 1)) + r / 2 := by
    have h1 : 2 * (x / 2) = 2 * (2 ^ p * (x / 2 ^ (p + 1)) + r / 2) := by
      have hx2 : 2 * (x / 2) = x := by omega
      have hr2 : 2 * (r / 2) = r := by omega
      have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
      rw [hx2]
      calc x = 2 ^ (p + 1) * (x / 2 ^ (p + 1)) + r := hx_eq
        _ = 2 * 2 ^ p * (x / 2 ^ (p + 1)) + r := by rw [hp2]
        _ = 2 * 2 ^ p * (x / 2 ^ (p + 1)) + 2 * (r / 2) := by rw [hr2]
        _ = 2 * (2 ^ p * (x / 2 ^ (p + 1)) + r / 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
  rw [hdiv, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

private lemma mod_half_odd {q d p x r : ℕ} (hq : q % 2 = 1) (hd : d % 2 = 1)
    (hmod : x % 2 ^ (p + 1) = r) (hodd : r % 2 = 1) :
    x % 2 = 1 ∧ ((q * x + d) / 2) % 2 ^ p = ((q * r + d) / 2) % 2 ^ p := by
  have hx_eq : x = 2 ^ (p + 1) * (x / 2 ^ (p + 1)) + r := by
    have := Nat.div_add_mod x (2 ^ (p + 1))
    omega
  have hx_odd : x % 2 = 1 := by
    rw [hx_eq, pow_succ', mul_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, hodd]
  have hqr_even : (q * r + d) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hq, hodd, hd]
  have hqx_even : (q * x + d) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hq, hx_odd, hd]
  refine ⟨hx_odd, ?_⟩
  have hdiv : (q * x + d) / 2 = q * 2 ^ p * (x / 2 ^ (p + 1)) + (q * r + d) / 2 := by
    have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
    have h1 : 2 * ((q * x + d) / 2) =
        2 * (q * 2 ^ p * (x / 2 ^ (p + 1)) + (q * r + d) / 2) := by
      have h2 : 2 * ((q * x + d) / 2) = q * x + d := by omega
      have h3 : 2 * ((q * r + d) / 2) = q * r + d := by omega
      rw [h2]
      calc q * x + d
        _ = q * (2 ^ (p + 1) * (x / 2 ^ (p + 1)) + r) + d := by conv_lhs => rw [hx_eq]
        _ = q * (2 * 2 ^ p * (x / 2 ^ (p + 1)) + r) + d := by rw [hp2]
        _ = 2 * (q * 2 ^ p * (x / 2 ^ (p + 1))) + (q * r + d) := by ring
        _ = 2 * (q * 2 ^ p * (x / 2 ^ (p + 1))) + 2 * ((q * r + d) / 2) := by rw [h3]
        _ = 2 * (q * 2 ^ p * (x / 2 ^ (p + 1)) + (q * r + d) / 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
  rw [hdiv, show q * 2 ^ p * (x / 2 ^ (p + 1)) = 2 ^ p * (q * (x / 2 ^ (p + 1))) by ring,
    Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

private lemma sieveEven_sound {q d p r k b a c x0 y k' b' a' c' : ℕ}
    (hmod : y % 2 ^ p = r) (heq : 2 ^ (k + b) * y = a * x0 + c)
    (hs : sieveEven q d p r k b a c = some (k', b', a', c')) :
    k' = k ∧ b ≤ b' ∧ 1 ≤ b' ∧ a' = a ∧ c' = c ∧
    let z := (qxCollatzT q d)^[b' - b] y
    z % 2 = 1 ∧ 2 ^ (k' + b') * z = a' * x0 + c' ∧
    ∀ j < b' - b, ((qxCollatzT q d)^[j] y) % 2 = 0 := by
  induction p generalizing r b y with
  | zero => simp [sieveEven] at hs
  | succ p ih =>
    unfold sieveEven at hs
    split_ifs at hs with hr1 hb1
    · cases hs
      have hy_odd : y % 2 = 1 := by
        have hx := Nat.div_add_mod y (2 ^ (p + 1))
        rw [hmod] at hx
        have hy_eq : y = 2 * (2 ^ p * (y / 2 ^ (p + 1))) + r := by
          calc y = 2 ^ (p + 1) * (y / 2 ^ (p + 1)) + r := hx.symm
            _ = (2 * 2 ^ p) * (y / 2 ^ (p + 1)) + r := by rw [pow_succ']
            _ = 2 * (2 ^ p * (y / 2 ^ (p + 1))) + r := by ring
        omega
      refine ⟨rfl, le_rfl, hb1, rfl, rfl, ?_, ?_, fun j hj => by omega⟩
      · simpa using hy_odd
      · simpa using heq
    · obtain ⟨hy_even, hmod'⟩ := mod_half_even hmod (by omega)
      have hstep : qxCollatzT q d y = y / 2 := by simp [qxCollatzT, hy_even]
      have heq' : 2 ^ (k + (b + 1)) * (qxCollatzT q d y) = a * x0 + c := by
        rw [hstep, show k + (b + 1) = (k + b) + 1 by omega, pow_succ, mul_assoc]
        have : 2 * (y / 2) = y := by omega
        rw [this, heq]
      rw [← hstep] at hmod'
      obtain ⟨hk', hble, hb1', ha', hc', hz_odd, hz_eq, hall⟩ := ih hmod' heq' hs
      refine ⟨hk', by omega, hb1', ha', hc', ?_, ?_, ?_⟩
      · have hsub : b' - b = (b' - (b + 1)) + 1 := by omega
        simpa [hsub, Function.iterate_succ_apply] using hz_odd
      · have hsub : b' - b = (b' - (b + 1)) + 1 := by omega
        simpa [hsub, Function.iterate_succ_apply] using hz_eq
      · intro j hj
        cases j with
        | zero => simpa using hy_even
        | succ j' =>
          simpa [Function.iterate_succ_apply] using hall j' (by omega)

private lemma sieveOdd_sound {q d p r k a c x0 y k' b' a' c' : ℕ}
    (hq : q % 2 = 1) (hd : d % 2 = 1)
    (hmod : y % 2 ^ p = r) (heq : 2 ^ k * y = a * x0 + c)
    (hs : sieveOdd q d p r k a c = some (k', b', a', c')) :
    k ≤ k' ∧ 1 ≤ k' ∧ 1 ≤ b' ∧
    let y1 := (qxCollatzT q d)^[k' - k] y
    let z := (qxCollatzT q d)^[b'] y1
    (∀ j < k' - k, ((qxCollatzT q d)^[j] y) % 2 = 1) ∧
    (∀ j < b', ((qxCollatzT q d)^[j] y1) % 2 = 0) ∧
    z % 2 = 1 ∧ 2 ^ (k' + b') * z = a' * x0 + c' := by
  induction p generalizing r k a c y with
  | zero => simp [sieveOdd] at hs
  | succ p ih =>
    unfold sieveOdd at hs
    split_ifs at hs with hr1 hk1
    · obtain ⟨hy_odd, hmod'⟩ := mod_half_odd hq hd hmod hr1
      have hstep : qxCollatzT q d y = (q * y + d) / 2 := by
        simp [qxCollatzT, hy_odd]
      have heq' : 2 ^ (k + 1) * (qxCollatzT q d y) =
          (q * a) * x0 + (q * c + d * 2 ^ k) := by
        have h2 := qxCollatzT_odd hq hd hy_odd
        rw [pow_succ, mul_assoc, h2]
        calc 2 ^ k * (q * y + d) = q * (2 ^ k * y) + d * 2 ^ k := by ring
          _ = q * (a * x0 + c) + d * 2 ^ k := by rw [heq]
          _ = (q * a) * x0 + (q * c + d * 2 ^ k) := by ring
      rw [← hstep] at hmod'
      obtain ⟨hkle, hk1', hb1', hodd_all, heven_all, hz_odd, hz_eq⟩ := ih hmod' heq' hs
      refine ⟨by omega, hk1', hb1', ?_, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa using hy_odd
        | succ j' => simpa [Function.iterate_succ_apply] using hodd_all j' (by omega)
      · have hsub : k' - k = (k' - (k + 1)) + 1 := by omega
        simpa [hsub, Function.iterate_succ_apply] using heven_all
      · have hsub : k' - k = (k' - (k + 1)) + 1 := by omega
        simpa [hsub, Function.iterate_succ_apply] using hz_odd
      · have hsub : k' - k = (k' - (k + 1)) + 1 := by omega
        simpa [hsub, Function.iterate_succ_apply] using hz_eq
    · have hy_even : y % 2 = 0 := by
        have hx := Nat.div_add_mod y (2 ^ (p + 1))
        rw [hmod] at hx
        have hy_eq : y = 2 * (2 ^ p * (y / 2 ^ (p + 1))) + r := by
          calc y = 2 ^ (p + 1) * (y / 2 ^ (p + 1)) + r := hx.symm
            _ = (2 * 2 ^ p) * (y / 2 ^ (p + 1)) + r := by rw [pow_succ']
            _ = 2 * (2 ^ p * (y / 2 ^ (p + 1))) + r := by ring
        omega
      have heq0 : 2 ^ (k + 0) * y = a * x0 + c := by simpa using heq
      obtain ⟨hk', _, hb1', ha', hc', hz_odd, hz_eq, heven_all⟩ := sieveEven_sound hmod heq0 hs
      subst hk' ha' hc'
      refine ⟨le_rfl, hk1, hb1', fun j hj => by omega, ?_, ?_, ?_⟩
      · simpa using heven_all
      · simpa using hz_odd
      · simpa using hz_eq

/-- Exact soundness of `sieveBlock`: any `x0 ≡ r (mod 2 ^ K)` follows an affine block
`2 ^ (k + b) * z = a * x0 + c` with odd `z = T^[b] (T^[k] x0)`. -/
theorem sieveBlock_sound {q d K r k b a c x0 : ℕ}
    (hq : q % 2 = 1) (hd : d % 2 = 1)
    (hs : sieveBlock q d K r = some (k, b, a, c)) (hmod : x0 % 2 ^ K = r % 2 ^ K) :
    1 ≤ k ∧ 1 ≤ b ∧
    let y1 := (qxCollatzT q d)^[k] x0
    let z := (qxCollatzT q d)^[b] y1
    (∀ j < k, ((qxCollatzT q d)^[j] x0) % 2 = 1) ∧
    (∀ j < b, ((qxCollatzT q d)^[j] y1) % 2 = 0) ∧
    z % 2 = 1 ∧ 2 ^ (k + b) * z = a * x0 + c := by
  have heq0 : 2 ^ 0 * x0 = 1 * x0 + 0 := by simp
  obtain ⟨_, hk1, hb1, hodd, heven, hz_odd, hz_eq⟩ := sieveOdd_sound hq hd hmod heq0 hs
  exact ⟨hk1, hb1, by simpa using hodd, by simpa using heven,
    by simpa using hz_odd, by simpa using hz_eq⟩

private lemma iter_eq_of_run {q d m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle q d m x ks bs) {k b : ℕ} (hb1 : 1 ≤ b)
    (hodd : ∀ j < k, ((qxCollatzT q d)^[j] (x ⟨0, hc.hm⟩)) % 2 = 1)
    (heven : ∀ j < b, ((qxCollatzT q d)^[j] ((qxCollatzT q d)^[k] (x ⟨0, hc.hm⟩))) % 2 = 0)
    (hz_odd : ((qxCollatzT q d)^[b] ((qxCollatzT q d)^[k] (x ⟨0, hc.hm⟩))) % 2 = 1) :
    (qxCollatzT q d)^[b] ((qxCollatzT q d)^[k] (x ⟨0, hc.hm⟩)) =
      x ⟨1 % m, Nat.mod_lt _ hc.hm⟩ := by
  have hk_eq : k = ks ⟨0, hc.hm⟩ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 := hc.odd_steps ⟨0, hc.hm⟩ k hlt
      have h4 : ((qxCollatzT q d)^[k] (x ⟨0, hc.hm⟩)) % 2 = 0 := by
        simpa using heven 0 hb1
      omega
    · have h1 := hodd (ks ⟨0, hc.hm⟩) hgt
      have h2 : ((qxCollatzT q d)^[ks ⟨0, hc.hm⟩] (x ⟨0, hc.hm⟩)) % 2 = 0 := by
        simpa using hc.even_steps ⟨0, hc.hm⟩ 0 (hc.hb ⟨0, hc.hm⟩)
      omega
  subst hk_eq
  have hb_eq : b = bs ⟨0, hc.hm⟩ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hc.even_steps ⟨0, hc.hm⟩ b hlt
      omega
    · have h1 := heven (bs ⟨0, hc.hm⟩) hgt
      rw [hc.transition ⟨0, hc.hm⟩] at h1
      have h2 := hc.odd_steps ⟨1 % m, Nat.mod_lt _ hc.hm⟩ 0
        (hc.hk ⟨1 % m, Nat.mod_lt _ hc.hm⟩)
      simp only [Function.iterate_zero, id_eq] at h2
      simp only [zero_add] at h1
      omega
  subst hb_eq
  exact hc.transition ⟨0, hc.hm⟩

/-- Soundness for minimum valleys of arbitrary `m`-cycles: if `sieveBlock q d K r = some (k,b,a,c)`
with `a < 2 ^ (k + b)`, then any `IsQxMCycle q d m x ks bs` whose minimum valley `x 0` satisfies
`x 0 % 2 ^ K = r % 2 ^ K` must obey `(2 ^ (k + b) - a) * x 0 ≤ c`. -/
theorem qx_mcycle_min_valley_contractive_bound {q d K r k b a c m : ℕ}
    {x ks bs : Fin m → ℕ} (hc : IsQxMCycle q d m x ks bs)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hs : sieveBlock q d K r = some (k, b, a, c))
    (hmod : x ⟨0, hc.hm⟩ % 2 ^ K = r % 2 ^ K)
    (_hcontr : a < 2 ^ (k + b)) :
    (2 ^ (k + b) - a) * x ⟨0, hc.hm⟩ ≤ c := by
  obtain ⟨_, hb1, hodd, heven, hz_odd, hz_eq⟩ :=
    sieveBlock_sound hc.hq_odd hc.hd_odd hs hmod
  have hzeq := iter_eq_of_run hc hb1 hodd heven hz_odd
  rw [hzeq] at hz_eq
  have hx1_ge : x ⟨0, hc.hm⟩ ≤ x ⟨1 % m, Nat.mod_lt _ hc.hm⟩ := hmin _
  have hle : 2 ^ (k + b) * x ⟨0, hc.hm⟩ ≤ a * x ⟨0, hc.hm⟩ + c := by
    calc 2 ^ (k + b) * x ⟨0, hc.hm⟩
      _ ≤ 2 ^ (k + b) * x ⟨1 % m, Nat.mod_lt _ hc.hm⟩ := Nat.mul_le_mul_left _ hx1_ge
      _ = a * x ⟨0, hc.hm⟩ + c := hz_eq
  rw [Nat.sub_mul]
  omega

/-- Boolean test checking whether residue `r (mod 2 ^ K)` is contractive-eliminated for all
`x 0 ≥ r` (with `x 0 ∉ allowed`). -/
def isPrunedResidue (q d K : ℕ) (allowed : List ℕ) (r : ℕ) : Bool :=
  match sieveBlock q d K r with
  | none => false
  | some (k, b, a, c) =>
    if a < 2 ^ (k + b) then
      let gap := 2 ^ (k + b) - a
      if c < gap * r then true
      else if c < gap * (r + 2 ^ K) && allowed.contains r then true
      else false
    else false

/-- Count pruned odd residue classes in `[0, 2 ^ K)`. -/
def countPrunedOdd (q d K : ℕ) (allowed : List ℕ) : ℕ :=
  ((List.range (2 ^ (K - 1))).filter (fun i => isPrunedResidue q d K allowed (2 * i + 1))).length

/-- Verify that every odd `r < 2 ^ K` outside `surviving` is pruned. -/
def checkSieveAll (q d K : ℕ) (allowed surviving : List ℕ) : Bool :=
  (List.range (2 ^ (K - 1))).all fun i =>
    let r := 2 * i + 1
    surviving.contains r || isPrunedResidue q d K allowed r

private theorem isPrunedResidue_sound {q d K r m : ℕ} {allowed : List ℕ}
    {x ks bs : Fin m → ℕ} (hc : IsQxMCycle q d m x ks bs)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hmod : x ⟨0, hc.hm⟩ % 2 ^ K = r)
    (hr_lt : r < 2 ^ K)
    (hpruned : isPrunedResidue q d K allowed r = true) :
    x ⟨0, hc.hm⟩ ∈ allowed := by
  unfold isPrunedResidue at hpruned
  cases hs : sieveBlock q d K r with
  | none => simp [hs] at hpruned
  | some tup =>
    rcases tup with ⟨k, b, a, c⟩
    simp only [hs] at hpruned
    split_ifs at hpruned with hcontr h1 h2
    · have hbd := qx_mcycle_min_valley_contractive_bound hc hmin hs
        (by rw [hmod, Nat.mod_eq_of_lt hr_lt]) hcontr
      have hx_ge : r ≤ x ⟨0, hc.hm⟩ := by
        have := Nat.div_add_mod (x ⟨0, hc.hm⟩) (2 ^ K); omega
      have hmul : (2 ^ (k + b) - a) * r ≤ (2 ^ (k + b) - a) * x ⟨0, hc.hm⟩ :=
        Nat.mul_le_mul_left _ hx_ge
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h2
      have hbd := qx_mcycle_min_valley_contractive_bound hc hmin hs
        (by rw [hmod, Nat.mod_eq_of_lt hr_lt]) hcontr
      have hx_eq_r : x ⟨0, hc.hm⟩ = r := by
        by_contra hne
        have hx_ge : r + 2 ^ K ≤ x ⟨0, hc.hm⟩ := by
          have hdm := Nat.div_add_mod (x ⟨0, hc.hm⟩) (2 ^ K)
          have hq1 : 1 ≤ x ⟨0, hc.hm⟩ / 2 ^ K := by
            apply Nat.pos_of_ne_zero
            intro h0
            rw [h0, mul_zero, zero_add] at hdm
            exact hne (hdm.symm.trans hmod)
          have : 2 ^ K * 1 ≤ 2 ^ K * (x ⟨0, hc.hm⟩ / 2 ^ K) := Nat.mul_le_mul_left _ hq1
          rw [mul_one] at this
          rw [hmod] at hdm
          linarith
        have hmul : (2 ^ (k + b) - a) * (r + 2 ^ K) ≤ (2 ^ (k + b) - a) * x ⟨0, hc.hm⟩ :=
          Nat.mul_le_mul_left _ hx_ge
        omega
      rw [hx_eq_r]
      exact h2.2

/-- Exact `3x+1` mod-256 surviving odd residue classes (42 of 128; 86 pruned). -/
def collatzSurvivingMod256 : List ℕ :=
  (List.range 128).filterMap fun i =>
    let r := 2 * i + 1
    if isPrunedResidue 3 1 8 [1] r then none else some r

/-- Exact `5x+1` mod-256 surviving odd residue classes (89 of 128; 39 pruned). -/
def fiveXOneSurvivingMod256 : List ℕ :=
  (List.range 128).filterMap fun i =>
    let r := 2 * i + 1
    if isPrunedResidue 5 1 8 [1, 13] r then none else some r

/-- Pure kernel certificate: `3x+1` mod 256 prunes exactly `86/128` odd residue classes. -/
theorem collatz_pruned_mod256_count : countPrunedOdd 3 1 8 [1] = 86 := by decide

/-- Pure kernel certificate: `3x+1` mod 256 leaves exactly `42` surviving odd residue classes. -/
theorem collatz_surviving_mod256_count : collatzSurvivingMod256.length = 42 := by decide

/-- Pure kernel certificate: `5x+1` mod 256 prunes exactly `39/128` odd residue classes. -/
theorem five_x_plus_one_pruned_mod256_count : countPrunedOdd 5 1 8 [1, 13] = 39 := by decide

/-- Pure kernel certificate: `5x+1` mod 256 leaves exactly `89` surviving odd residue classes. -/
theorem five_x_plus_one_surviving_mod256_count : fiveXOneSurvivingMod256.length = 89 := by decide

/-- **Arbitrary-`m` `3x+1` mod-256 sieve theorem**: for ANY `m ≥ 1` and ANY `3x+1` `m`-cycle
with minimum odd valley `x₀ > 1`, `x₀ % 256` must lie in the `42` surviving residue classes
(`86/128 = 67.19%` eliminated unconditionally). -/
theorem collatz_mcycle_min_valley_sieve_mod256 {m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle 3 1 m x ks bs)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hgt1 : 1 < x ⟨0, hc.hm⟩) :
    x ⟨0, hc.hm⟩ % 256 ∈ collatzSurvivingMod256 := by
  have hx_odd : x ⟨0, hc.hm⟩ % 2 = 1 := by
    simpa using hc.odd_steps ⟨0, hc.hm⟩ 0 (hc.hk ⟨0, hc.hm⟩)
  set r := x ⟨0, hc.hm⟩ % 256
  have hr_lt : r < 256 := Nat.mod_lt _ (by decide)
  have hr_odd : r % 2 = 1 := by omega
  have hnot_pruned : isPrunedResidue 3 1 8 [1] r = false := by
    by_contra htrue
    have hpr : isPrunedResidue 3 1 8 [1] r = true := Bool.eq_true_of_ne_false htrue
    have hmem := isPrunedResidue_sound hc hmin rfl hr_lt hpr
    have : x ⟨0, hc.hm⟩ = 1 := by simpa using hmem
    omega
  unfold collatzSurvivingMod256
  rw [List.mem_filterMap]
  refine ⟨r / 2, List.mem_range.mpr (by omega), ?_⟩
  have hreq : 2 * (r / 2) + 1 = r := by omega
  simp [hreq, hnot_pruned]

/-- **Arbitrary-`m` `5x+1` mod-256 sieve theorem**: for ANY `m ≥ 1` and ANY `5x+1` `m`-cycle
with minimum odd valley `x₀ ∉ {1, 13}`, `x₀ % 256` must lie in the `89` surviving residue classes
(`39/128 = 30.47%` eliminated unconditionally). -/
theorem five_x_plus_one_mcycle_min_valley_sieve_mod256 {m : ℕ} {x ks bs : Fin m → ℕ}
    (hc : IsQxMCycle 5 1 m x ks bs)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hne1 : x ⟨0, hc.hm⟩ ≠ 1) (hne13 : x ⟨0, hc.hm⟩ ≠ 13) :
    x ⟨0, hc.hm⟩ % 256 ∈ fiveXOneSurvivingMod256 := by
  have hx_odd : x ⟨0, hc.hm⟩ % 2 = 1 := by
    simpa using hc.odd_steps ⟨0, hc.hm⟩ 0 (hc.hk ⟨0, hc.hm⟩)
  set r := x ⟨0, hc.hm⟩ % 256
  have hr_lt : r < 256 := Nat.mod_lt _ (by decide)
  have hr_odd : r % 2 = 1 := by omega
  have hnot_pruned : isPrunedResidue 5 1 8 [1, 13] r = false := by
    by_contra htrue
    have hpr : isPrunedResidue 5 1 8 [1, 13] r = true := Bool.eq_true_of_ne_false htrue
    have hmem := isPrunedResidue_sound hc hmin rfl hr_lt hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h13
    · exact hne1 h1
    · exact hne13 h13
  unfold fiveXOneSurvivingMod256
  rw [List.mem_filterMap]
  refine ⟨r / 2, List.mem_range.mpr (by omega), ?_⟩
  have hreq : 2 * (r / 2) + 1 = r := by omega
  simp [hreq, hnot_pruned]

end CollatzLab.ConditionalABC.Certs
