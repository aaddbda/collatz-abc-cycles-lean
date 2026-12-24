/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.EliahouCycle
public import CollatzLab.SteinerCycle
public import CollatzLab.CertMod10
import all CollatzLab.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simons-de Weger (2005) m-Cycle Bounds and Upgraded Unconditional Cycle Obstructions

This module implements:
1. A structural binary-exponentiation helper `fastPowAux` for kernel reflection of huge integer
   power inequalities without `native_decide`.
2. A bridge from `syracuse` / `HasDescent` to `collatzT` iterates, accelerating kernel
   convergence below `100352 = 98 * 1024` via `certifiesDescent 6 10`.
3. The unconditional Eliahou upgrade `eliahou_nontrivial_cycle_ge_971` (`≥ 971` odd steps,
   `≥ 1539` total compressed steps).
4. The Simons-de Weger `IsMCycle` formalism, cyclic block product bounds, Farey pair reduction,
   and unconditional bounds for `m ≤ 93` (`≥ 2301` odd steps), `m ≤ 6` (`≥ 15601` odd),
   and Steiner 1-circuits (`≥ 47468` odd steps).
-/

public section

namespace CollatzLab

/-! ## 1. Fast Structural Binary Exponentiation -/

/-- Structural binary exponentiation with logarithmic recursion depth `fuel`. -/
@[expose] def fastPowAux (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
    if e == 0 then 1
    else
      let h := fastPowAux b fuel (e / 2)
      if e % 2 == 0 then h * h else h * h * b

lemma fastPowAux_eq (b fuel e : ℕ) (he : e < 2 ^ fuel) :
    fastPowAux b fuel e = b ^ e := by
  induction fuel generalizing e with
  | zero =>
    rw [pow_zero] at he
    have he0 : e = 0 := by omega
    subst he0
    simp [fastPowAux]
  | succ fuel ih =>
    by_cases h0 : e = 0
    · subst h0
      simp [fastPowAux]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by rw [pow_succ]
        omega
      have ih_val := ih (e / 2) hhalf
      simp only [fastPowAux, beq_iff_eq, h0, ↓reduceIte, ih_val]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hdecomp : 2 * (e / 2) = e := by omega
        calc
          b ^ (e / 2) * b ^ (e / 2) = b ^ (e / 2 + e / 2) := (pow_add b _ _).symm
          _ = b ^ e := by
            congr 1
            omega
      · simp only [hev, ↓reduceIte]
        have hdecomp : 2 * (e / 2) + 1 = e := by omega
        calc
          b ^ (e / 2) * b ^ (e / 2) * b = b ^ (e / 2 + e / 2 + 1) := by
            rw [← pow_add, pow_succ]
          _ = b ^ e := by
            congr 1
            omega

private lemma pow_lt_pow_of_fastPow {b1 e1 b2 e2 fuel : ℕ}
    (he1 : e1 < 2 ^ fuel) (he2 : e2 < 2 ^ fuel)
    (hcheck : decide (fastPowAux b1 fuel e1 < fastPowAux b2 fuel e2) = true) :
    b1 ^ e1 < b2 ^ e2 := by
  rw [← fastPowAux_eq b1 fuel e1 he1, ← fastPowAux_eq b2 fuel e2 he2]
  exact decide_eq_true_eq.mp hcheck

private lemma mul_pow_le_mul_pow_of_fastPow {a1 e1 b1 f1 a2 e2 b2 f2 fuel : ℕ}
    (he1 : e1 < 2 ^ fuel) (hf1 : f1 < 2 ^ fuel)
    (he2 : e2 < 2 ^ fuel) (hf2 : f2 < 2 ^ fuel)
    (hcheck :
      decide (fastPowAux a1 fuel e1 * fastPowAux b1 fuel f1 ≤
        fastPowAux a2 fuel e2 * fastPowAux b2 fuel f2) = true) :
    a1 ^ e1 * b1 ^ f1 ≤ a2 ^ e2 * b2 ^ f2 := by
  rw [← fastPowAux_eq a1 fuel e1 he1, ← fastPowAux_eq b1 fuel f1 hf1,
    ← fastPowAux_eq a2 fuel e2 he2, ← fastPowAux_eq b2 fuel f2 hf2]
  exact decide_eq_true_eq.mp hcheck

/-! ## 2. Syracuse-to-collatzT Bridge -/

lemma collatzT_iter_two_pow_mul (a q : ℕ) :
    collatzT^[a] (2 ^ a * q) = q := by
  induction a generalizing q with
  | zero => simp
  | succ a ih =>
    have hev : 2 ^ (a + 1) * q = 2 * (2 ^ a * q) := by
      rw [pow_succ', mul_assoc]
    rw [Function.iterate_succ_apply, hev, collatzT_two_mul]
    exact ih q

/-- Every Syracuse step starting at an odd `n` equals `v2 (3 * n + 1)` compressed
`collatzT` steps. -/
theorem collatzT_iter_eq_syracuse {n : ℕ} (hn : n % 2 = 1) :
    collatzT^[v2 (3 * n + 1)] n = syracuse n := by
  set a := v2 (3 * n + 1)
  have ha1 : 1 ≤ a := by
    have hne : 3 * n + 1 ≠ 0 := by omega
    have hdvd : 2 ^ 1 ∣ 3 * n + 1 := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hdvd
  have hstep1 : collatzT n = (3 * n + 1) / 2 := collatzT_odd hn
  have hmul : 2 ^ a * syracuse n = 3 * n + 1 := mul_syracuse_eq n
  have ha_eq : a = (a - 1) + 1 := by omega
  have hdiv : (3 * n + 1) / 2 = 2 ^ (a - 1) * syracuse n := by
    conv_lhs => rw [← hmul, ha_eq]
    rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by norm_num)]
  conv_lhs =>
    rw [ha_eq, Function.iterate_add_apply, Function.iterate_one, hstep1, hdiv]
  exact collatzT_iter_two_pow_mul (a - 1) (syracuse n)

/-- Every `s`-step `syracuseIter` trajectory from an odd integer occurs along `collatzT`. -/
theorem exists_collatzT_iter_eq_syracuseIter (s : ℕ) {n : ℕ} (hn : n % 2 = 1) :
    ∃ t : ℕ, collatzT^[t] n = syracuseIter s n := by
  induction s generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    rcases ih (syracuse_odd n) with ⟨t2, ht2⟩
    refine ⟨t2 + v2 (3 * n + 1), ?_⟩
    rw [Function.iterate_add_apply, collatzT_iter_eq_syracuse hn, ht2]
    rfl

/-- Any `HasDescent k n` witness yields a compressed `collatzT` descent step. -/
theorem exists_collatzT_descent_of_hasDescent {k n : ℕ} (hn : n % 2 = 1)
    (hd : HasDescent k n) : ∃ t : ℕ, collatzT^[t] n < n := by
  rcases hd with ⟨s, _, _, hs⟩
  rcases exists_collatzT_iter_eq_syracuseIter s hn with ⟨t, ht⟩
  exact ⟨t, ht ▸ hs⟩

/-! ## 3. Mod-1024-Accelerated Reflected Descent < 100352 -/

/-- Unrolled 4-step bounded-fuel descent checker to keep kernel recursion shallow. -/
@[expose] def checkDescendLoop4 (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
    let n1 := collatzT cur
    if n1 < target then true
    else
      let n2 := collatzT n1
      if n2 < target then true
      else
        let n3 := collatzT n2
        if n3 < target then true
        else
          let n4 := collatzT n3
          if n4 < target then true
          else checkDescendLoop4 target f n4

/-- Binary-tree range checker testing `checkDescendLoop4 (1024 * q + r)` across
`q ∈ [start, start + len)`. -/
@[expose] def checkAllQuots (loopFuel r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => len == 0
  | fuel + 1, start, len =>
    if len == 0 then true
    else if len == 1 then
      let n := 1024 * start + r
      if n ≤ 1 then true
      else checkDescendLoop4 n loopFuel n
    else
      let mid := len / 2
      checkAllQuots loopFuel r fuel start mid &&
        checkAllQuots loopFuel r fuel (start + mid) (len - mid)

/-- Binary-tree range checker over odd residues `r = 2 * j + 1` mod `1024` for
`j ∈ [start, start + len)`, falling back to `checkAllQuots` only on residues not closed by
`certifiesDescent 6 10`. -/
@[expose] def checkMod1024Residues (loopFuel qFuel qLen : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => len == 0
  | fuel + 1, start, len =>
    if len == 0 then true
    else if len == 1 then
      let r := 2 * start + 1
      if certifiesDescent 6 10 r then true
      else checkAllQuots loopFuel r qFuel 0 qLen
    else
      let mid := len / 2
      checkMod1024Residues loopFuel qFuel qLen fuel start mid &&
        checkMod1024Residues loopFuel qFuel qLen fuel (start + mid) (len - mid)

private lemma checkDescendLoop4_sound (target : ℕ) :
    ∀ (f cur : ℕ), checkDescendLoop4 target f cur = true →
      ∃ s : ℕ, collatzT^[s] cur < target := by
  intro f
  induction f with
  | zero =>
    intro cur h
    simp [checkDescendLoop4] at h
  | succ f ih =>
    intro cur h
    simp only [checkDescendLoop4] at h
    by_cases h1 : collatzT cur < target
    · exact ⟨1, by simpa using h1⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : collatzT (collatzT cur) < target
      · exact ⟨2, by simpa using h2⟩
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : collatzT (collatzT (collatzT cur)) < target
        · exact ⟨3, by simpa using h3⟩
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : collatzT (collatzT (collatzT (collatzT cur))) < target
          · exact ⟨4, by simpa using h4⟩
          · simp only [h4, ↓reduceIte] at h
            rcases ih (collatzT (collatzT (collatzT (collatzT cur)))) h with ⟨s, hs⟩
            exact ⟨s + 4, by
              rwa [Function.iterate_succ_apply, Function.iterate_succ_apply,
                Function.iterate_succ_apply, Function.iterate_succ_apply]⟩

private lemma checkAllQuots_sound (loopFuel r : ℕ) :
    ∀ (fuel start len : ℕ),
      checkAllQuots loopFuel r fuel start len = true →
      ∀ q, start ≤ q → q < start + len → 1 < 1024 * q + r →
        ∃ s : ℕ, collatzT^[s] (1024 * q + r) < 1024 * q + r := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h q h1 h2 _
    simp only [checkAllQuots, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro start len h q h1 h2 hn1
    by_cases h0 : len = 0
    · omega
    · by_cases h1len : len = 1
      · simp only [checkAllQuots, beq_iff_eq, h1len, ↓reduceIte] at h
        have hqs : q = start := by omega
        subst hqs
        have hn1' : ¬ (1024 * q + r ≤ 1) := by omega
        simp only [hn1', ↓reduceIte] at h
        exact checkDescendLoop4_sound (1024 * q + r) loopFuel (1024 * q + r) h
      · simp only [checkAllQuots, beq_iff_eq, h0, h1len, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : q < start + len / 2
        · exact ih start (len / 2) h.1 q h1 hlt hn1
        · exact ih (start + len / 2) (len - len / 2) h.2 q (by omega) (by omega) hn1

private lemma checkMod1024Residues_sound (loopFuel qFuel qLen : ℕ) :
    ∀ (fuel start len : ℕ),
      checkMod1024Residues loopFuel qFuel qLen fuel start len = true →
      ∀ j, start ≤ j → j < start + len →
        ∀ q, q < qLen → 1 < 1024 * q + (2 * j + 1) →
          ∃ s : ℕ, collatzT^[s] (1024 * q + (2 * j + 1)) < 1024 * q + (2 * j + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro start len h j h1 h2
    simp only [checkMod1024Residues, beq_iff_eq] at h
    omega
  | succ fuel ih =>
    intro start len h j h1 h2 q hq hn1
    by_cases h0 : len = 0
    · omega
    · by_cases h1len : len = 1
      · simp only [checkMod1024Residues, beq_iff_eq, h1len, ↓reduceIte] at h
        have hjs : j = start := by omega
        subst hjs
        set r := 2 * j + 1
        by_cases hcert : certifiesDescent 6 10 r = true
        · have hmod : (1024 * q + r) % 2 ^ 10 = r := by
            have hr_lt_pow : r < 1024 := by
              unfold certifiesDescent at hcert
              by_contra hlt
              have h210 : 2 ^ 10 ≤ r := by
                have : 1024 = 2 ^ 10 := by norm_num
                omega
              simp only [OfNat.ofNat_ne_zero, h210, or_true, ↓reduceIte,
                Bool.false_eq_true] at hcert
            have h1024 : 2 ^ 10 = 1024 := by norm_num
            rw [h1024]
            omega
          have hodd : (1024 * q + r) % 2 = 1 := by
            dsimp [r]
            omega
          have hd := hasDescent_of_certifiesDescent hcert hmod hn1
          exact exists_collatzT_descent_of_hasDescent hodd hd
        · simp only [hcert, Bool.false_eq_true, ↓reduceIte] at h
          exact checkAllQuots_sound loopFuel r qFuel 0 qLen h q (by omega) (by omega) hn1
      · simp only [checkMod1024Residues, beq_iff_eq, h0, h1len, ↓reduceIte,
          Bool.and_eq_true] at h
        by_cases hlt : j < start + len / 2
        · exact ih start (len / 2) h.1 j h1 hlt q hq hn1
        · exact ih (start + len / 2) (len - len / 2) h.2 j (by omega) (by omega) q hq hn1

private lemma check_mod1024_shard0 :
    checkMod1024Residues 36 8 98 8 0 128 = true := by rfl

private lemma check_mod1024_shard1 :
    checkMod1024Residues 36 8 98 8 128 128 = true := by rfl

private lemma check_mod1024_shard2 :
    checkMod1024Residues 36 8 98 8 256 128 = true := by rfl

private lemma check_mod1024_shard3 :
    checkMod1024Residues 36 8 98 8 384 128 = true := by rfl

private lemma odd_descend_lt_100352 (n : ℕ) (hn1 : 1 < n) (hodd : n % 2 = 1)
    (hlt : n < 100352) : ∃ s : ℕ, collatzT^[s] n < n := by
  set q := n / 1024
  set j := (n % 1024) / 2
  have hq : q < 98 := by omega
  have hj : j < 512 := by omega
  have hdecomp : 1024 * q + (2 * j + 1) = n := by omega
  have hn1' : 1 < 1024 * q + (2 * j + 1) := by omega
  rw [← hdecomp]
  by_cases h0 : j < 128
  · exact checkMod1024Residues_sound 36 8 98 8 0 128 check_mod1024_shard0
      j (by omega) h0 q hq hn1'
  · by_cases h1 : j < 256
    · exact checkMod1024Residues_sound 36 8 98 8 128 128 check_mod1024_shard1
        j (by omega) h1 q hq hn1'
    · by_cases h2 : j < 384
      · exact checkMod1024Residues_sound 36 8 98 8 256 128 check_mod1024_shard2
          j (by omega) h2 q hq hn1'
      · exact checkMod1024Residues_sound 36 8 98 8 384 128 check_mod1024_shard3
          j (by omega) hj q hq hn1'

/-- Every positive integer `n < 100352 = 98 * 1024` reaches `1` under `collatzT`
(verified inside the Lean 4 kernel via `CertMod10` + 4-shard binary reflection). -/
theorem collatzReachesOne_lt_100352 : ∀ n, 1 ≤ n → n < 100352 → CollatzReachesOne n := by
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
      · have hodd : n % 2 = 1 := by omega
        rcases odd_descend_lt_100352 n hn2 hodd hlt with ⟨t, ht⟩
        have ht_pos : 1 ≤ collatzT^[t] n := collatzT_iter_pos hn1 t
        rcases ih (collatzT^[t] n) ht ht_pos (by omega) with ⟨s, hs⟩
        exact ⟨s + t, by rwa [Function.iterate_add_apply]⟩

/-! ## 4. Unconditional Upgrade of Eliahou (1993) to ≥ 971 Odd / ≥ 1539 Total Steps -/

/-- Unconditional Eliahou (1993) theorem: any non-trivial Collatz cycle has at least `971`
odd steps and `1539` compressed steps (upgraded from `306 / 485` via `M = 100352`). -/
theorem eliahou_nontrivial_cycle_ge_971 {x N : ℕ} (hc : IsCollatzCycle x N)
    (hnt : ¬ CollatzReachesOne x) :
    971 ≤ oddStepCount N x ∧ 1539 ≤ N := by
  have hm : ∀ j < N, 100352 ≤ collatzT^[j] x :=
    nontrivial_cycle_min_ge hc hnt collatzReachesOne_lt_100352
  have h_lo : 2 ^ 1054 < 3 ^ 665 :=
    pow_lt_pow_of_fastPow (fuel := 12) (by decide) (by decide) (by rfl)
  have h_farey : 485 * 665 = 1054 * 306 + 1 := by norm_num
  have h_m : (3 * 100352 + 1) ^ 306 < 2 ^ 485 * 100352 ^ 306 := by
    have h8 : 3 * 100352 + 1 = 301057 := by norm_num
    rw [h8]
    have hmle := mul_pow_le_mul_pow_of_fastPow
      (a1 := 301057) (e1 := 306) (b1 := 301057) (f1 := 0)
      (a2 := 2) (e2 := 485) (b2 := 100352) (f2 := 306) (fuel := 10)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
    have hodd : (301057 ^ 306) % 2 = 1 := by
      have hpow_odd : ∀ x e : ℕ, x % 2 = 1 → (x ^ e) % 2 = 1 := by
        intro x e hx
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [pow_succ, Nat.mul_mod, ihe, hx]
      exact hpow_odd 301057 306 (by norm_num)
    have heven : (2 ^ 485 * 100352 ^ 306) % 2 = 0 := by
      have hd : 2 ∣ 2 ^ 485 := dvd_pow_self 2 (by omega)
      rcases hd with ⟨q, hq⟩
      rw [hq, mul_assoc]
      omega
    simp only [pow_zero, mul_one] at hmle
    omega
  exact eliahou_farey_lower_bound hc (by omega) hm (by omega) h_lo h_farey h_m

/-! ## 5. Simons-de Weger (2005) m-Cycle Formalization & Unconditional Bounds -/

/-- A compressed Collatz `m`-circuit (`m`-cycle) decomposed into `m ≥ 1` monotonic blocks:
each block `i` starts at local minimum `x i`, takes `r i ≥ 1` consecutive odd steps followed by
`s i ≥ 1` consecutive even steps, arriving at `x ((i + 1) % m)`. -/
structure IsMCycle (m : ℕ) (x r s : Fin m → ℕ) : Prop where
  hm : 1 ≤ m
  hx : ∀ i, 1 ≤ x i
  hr : ∀ i, 1 ≤ r i
  hs : ∀ i, 1 ≤ s i
  odd_steps : ∀ i, ∀ j < r i, (collatzT^[j] (x i)) % 2 = 1
  even_steps : ∀ i, ∀ j < s i, (collatzT^[j] (collatzT^[r i] (x i))) % 2 = 0
  transition : ∀ i : Fin m,
    collatzT^[s i] (collatzT^[r i] (x i)) = x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Total number of odd steps in an `m`-cycle. -/
def mCycleOddSteps {m : ℕ} (r : Fin m → ℕ) : ℕ := ∑ i : Fin m, r i

/-- Total number of compressed steps in an `m`-cycle. -/
def mCycleLen {m : ℕ} (r s : Fin m → ℕ) : ℕ := ∑ i : Fin m, (r i + s i)

private lemma mcycle_block_eq {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (i : Fin m) :
    2 ^ (r i + s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ (hc.hm)⟩ + 2 ^ (r i) =
      3 ^ (r i) * x i + 3 ^ (r i) := by
  have hodd := collatzT_odd_run (x i) (r i) (hc.odd_steps i) (r i) (le_refl _)
  have heven := collatzT_even_run (collatzT^[r i] (x i)) (s i) (hc.even_steps i) (s i) (le_refl _)
  rw [hc.transition i] at heven
  calc
    2 ^ (r i + s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ (hc.hm)⟩ + 2 ^ (r i)
      = 2 ^ (r i) * (2 ^ (s i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ (hc.hm)⟩ + 1) := by
        rw [mul_add, ← mul_assoc, ← pow_add, mul_one]
    _ = 2 ^ (r i) * (collatzT^[r i] (x i) + 1) := by rw [heven]
    _ = 3 ^ (r i) * (x i + 1) := hodd
    _ = 3 ^ (r i) * x i + 3 ^ (r i) := by rw [mul_add, mul_one]

private lemma prod_x_next_eq_prod_x {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ) :
    ∏ i : Fin m, x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = ∏ i : Fin m, x i := by
  refine Finset.prod_bij (fun i _ => (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    simp only [Fin.mk.injEq] at hab
    ext
    have ha : a.val < m := a.isLt
    have hb : b.val < m := b.isLt
    by_cases ha1 : a.val + 1 = m <;> by_cases hb1 : b.val + 1 = m
    · omega
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      omega
  · intro b _
    by_cases hb0 : b.val = 0
    · refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      have hmod : (m - 1 + 1) % m = 0 := by
        rw [Nat.sub_add_cancel hm, Nat.mod_self]
      simpa [hb0] using hmod
    · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      have hmod : (b.val - 1 + 1) % m = b.val := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt b.isLt]
      exact hmod

/-- Simons-de Weger (2005) cyclic exponential product inequalities for any `m`-cycle
whose local minima satisfy `∀ i, xmin ≤ x i` (`xmin ≥ 1`):
`3 ^ K < 2 ^ N` and `2 ^ N * xmin ^ m < 3 ^ K * (xmin + 1) ^ m`. -/
theorem simons_de_weger_mcycle_bounds {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) {xmin : ℕ} (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i) :
    3 ^ mCycleOddSteps r < 2 ^ mCycleLen r s ∧
      2 ^ mCycleLen r s * xmin ^ m < 3 ^ mCycleOddSteps r * (xmin + 1) ^ m := by
  have hm_pos : 0 < m := hc.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let next : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hblk_lo : ∀ i : Fin m, 3 ^ (r i) * x i < 2 ^ (r i + s i) * x (next i) := by
    intro i
    have heq := mcycle_block_eq hc i
    have hr1 : 1 ≤ r i := hc.hr i
    have h23 : 2 ^ (r i) < 3 ^ (r i) := Nat.pow_lt_pow_left (by omega) (by omega)
    dsimp [next]
    omega
  have hblk_hi : ∀ i : Fin m, 2 ^ (r i + s i) * x (next i) * xmin <
      3 ^ (r i) * x i * (xmin + 1) := by
    intro i
    have heq := mcycle_block_eq hc i
    have hxi : xmin ≤ x i := hmin i
    have h2pos : 0 < 2 ^ (r i) := by positivity
    have hstep1 : 2 ^ (r i + s i) * x (next i) < 3 ^ (r i) * (x i + 1) := by
      dsimp [next]
      nlinarith
    have hmul1 : 2 ^ (r i + s i) * x (next i) * xmin < 3 ^ (r i) * (x i + 1) * xmin :=
      Nat.mul_lt_mul_of_pos_right hstep1 hxmin
    have hcross : (x i + 1) * xmin ≤ x i * (xmin + 1) := by nlinarith
    have hmul2 : 3 ^ (r i) * ((x i + 1) * xmin) ≤ 3 ^ (r i) * (x i * (xmin + 1)) :=
      Nat.mul_le_mul_left _ hcross
    nlinarith
  have hprod_x_pos : 0 < ∏ i : Fin m, x i := by
    refine Finset.prod_pos ?_
    intro i _
    exact hc.hx i
  have hprod_lo :
      (∏ i : Fin m, (3 ^ (r i) * x i)) < ∏ i : Fin m, (2 ^ (r i + s i) * x (next i)) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => Nat.mul_pos (by positivity) (hc.hx i))
      (fun i _ => hblk_lo i) hne
  have hprod_lo_lhs : ∏ i : Fin m, (3 ^ (r i) * x i) =
      3 ^ mCycleOddSteps r * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  have hprod_lo_rhs : ∏ i : Fin m, (2 ^ (r i + s i) * x (next i)) =
      2 ^ mCycleLen r s * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_x_next_eq_prod_x hm_pos x]
    rfl
  rw [hprod_lo_lhs, hprod_lo_rhs] at hprod_lo
  have h3_lt_2 : 3 ^ mCycleOddSteps r < 2 ^ mCycleLen r s :=
    (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_lo
  have hprod_hi :
      (∏ i : Fin m, (2 ^ (r i + s i) * x (next i) * xmin)) <
        ∏ i : Fin m, (3 ^ (r i) * x i * (xmin + 1)) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => Nat.mul_pos (Nat.mul_pos (by positivity) (hc.hx (next i))) hxmin)
      (fun i _ => hblk_hi i) hne
  have hprod_hi_lhs : ∏ i : Fin m, (2 ^ (r i + s i) * x (next i) * xmin) =
      (2 ^ mCycleLen r s * xmin ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      prod_x_next_eq_prod_x hm_pos x, Finset.prod_const, Finset.card_fin]
    dsimp [mCycleLen]
    ring
  have hprod_hi_rhs : ∏ i : Fin m, (3 ^ (r i) * x i * (xmin + 1)) =
      (3 ^ mCycleOddSteps r * (xmin + 1) ^ m) * ∏ i : Fin m, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_fin]
    dsimp [mCycleOddSteps]
    ring
  rw [hprod_hi_lhs, hprod_hi_rhs] at hprod_hi
  have h_hi : 2 ^ mCycleLen r s * xmin ^ m < 3 ^ mCycleOddSteps r * (xmin + 1) ^ m :=
    (Nat.mul_lt_mul_right hprod_x_pos).mp hprod_hi
  exact ⟨h3_lt_2, h_hi⟩

private lemma farey_elim_K {p_lo q_lo p_hi q_hi K N : ℕ}
    (h_farey : p_hi * q_lo = p_lo * q_hi + 1)
    (h1 : p_lo * K < q_lo * N) (h2 : q_hi * N < p_hi * K) :
    q_lo + q_hi ≤ K ∧ p_lo + p_hi ≤ N := by
  set β := q_lo * N - p_lo * K
  set α := p_hi * K - q_hi * N
  have hα1 : 1 ≤ α := by omega
  have hβ1 : 1 ≤ β := by omega
  have hαZ : (α : ℤ) + q_hi * N = p_hi * K := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt h2)
  have hβZ : (β : ℤ) + p_lo * K = q_lo * N := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt h1)
  have hfZ : (p_hi : ℤ) * q_lo = p_lo * q_hi + 1 := by exact_mod_cast h_farey
  have hKZ : (K : ℤ) = α * q_lo + β * q_hi := by nlinarith only [hαZ, hβZ, hfZ]
  have hNZ : (N : ℤ) = α * p_lo + β * p_hi := by nlinarith only [hαZ, hβZ, hfZ]
  have hK_lin : K = α * q_lo + β * q_hi := by exact_mod_cast hKZ
  have hN_lin : N = α * p_lo + β * p_hi := by exact_mod_cast hNZ
  refine ⟨?_, ?_⟩
  · have hq1 : 1 * q_lo ≤ α * q_lo := Nat.mul_le_mul_right q_lo hα1
    have hq2 : 1 * q_hi ≤ β * q_hi := Nat.mul_le_mul_right q_hi hβ1
    omega
  · have hp1 : 1 * p_lo ≤ α * p_lo := Nat.mul_le_mul_right p_lo hα1
    have hp2 : 1 * p_hi ≤ β * p_hi := Nat.mul_le_mul_right p_hi hβ1
    omega

/-- General Farey convergent / semiconvergent lower bound for any `m`-cycle
with all local minima `≥ xmin ≥ 1` (`Simons-de Weger 2005`):
given `2^p_lo < 3^q_lo`, `p_hi * q_lo = p_lo * q_hi + 1`, and
`(xmin + 1)^m * 3^q_hi ≤ xmin^m * 2^p_hi`, we get `q_lo + q_hi ≤ K` and `p_lo + p_hi ≤ N`. -/
theorem simons_de_weger_farey_bound {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) {xmin p_lo q_lo p_hi q_hi : ℕ}
    (hxmin : 1 ≤ xmin) (hmin : ∀ i, xmin ≤ x i)
    (_hq_lo : 1 ≤ q_lo) (_hq_hi : 1 ≤ q_hi)
    (h_lo : 2 ^ p_lo < 3 ^ q_lo)
    (h_farey : p_hi * q_lo = p_lo * q_hi + 1)
    (h_hi : (xmin + 1) ^ m * 3 ^ q_hi ≤ xmin ^ m * 2 ^ p_hi) :
    q_lo + q_hi ≤ mCycleOddSteps r ∧ p_lo + p_hi ≤ mCycleLen r s := by
  rcases simons_de_weger_mcycle_bounds hc hxmin hmin with ⟨h3_lt_2, hm_lt⟩
  set K := mCycleOddSteps r
  set N := mCycleLen r s
  have hK_pos : 1 ≤ K := by
    have hr0 := hc.hr ⟨0, hc.hm⟩
    have hle : r ⟨0, hc.hm⟩ ≤ ∑ i : Fin m, r i :=
      Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact le_trans hr0 hle
  have hN_pos : 1 ≤ N := by
    have hr0 := hc.hr ⟨0, hc.hm⟩
    have hle : r ⟨0, hc.hm⟩ + s ⟨0, hc.hm⟩ ≤ ∑ i : Fin m, (r i + s i) :=
      Finset.single_le_sum (f := fun i => r i + s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact le_trans (by omega : 1 ≤ r ⟨0, hc.hm⟩ + s ⟨0, hc.hm⟩) hle
  have hxm_pos : 0 < xmin ^ m := Nat.pow_pos hxmin
  have h_hi_strict : 3 ^ q_hi < 2 ^ p_hi := by
    have hm0 : m ≠ 0 := by
      have := hc.hm
      omega
    have hxlt : xmin ^ m < (xmin + 1) ^ m := Nat.pow_lt_pow_left (by omega) hm0
    have hmul2 : xmin ^ m * 3 ^ q_hi < (xmin + 1) ^ m * 3 ^ q_hi :=
      Nat.mul_lt_mul_of_pos_right hxlt (by positivity)
    exact (Nat.mul_lt_mul_left hxm_pos).mp (lt_of_lt_of_le hmul2 h_hi)
  have h2N3q : 2 ^ N * 3 ^ q_hi < 3 ^ K * 2 ^ p_hi := by
    have hsub1 : (2 ^ N * xmin ^ m) * ((xmin + 1) ^ m * 3 ^ q_hi) <
        (3 ^ K * (xmin + 1) ^ m) * (xmin ^ m * 2 ^ p_hi) := by
      calc
        (2 ^ N * xmin ^ m) * ((xmin + 1) ^ m * 3 ^ q_hi)
          < (3 ^ K * (xmin + 1) ^ m) * ((xmin + 1) ^ m * 3 ^ q_hi) :=
            Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
        _ ≤ (3 ^ K * (xmin + 1) ^ m) * (xmin ^ m * 2 ^ p_hi) :=
            Nat.mul_le_mul_left _ h_hi
    have hlhs_eq : (2 ^ N * xmin ^ m) * ((xmin + 1) ^ m * 3 ^ q_hi) =
        (2 ^ N * 3 ^ q_hi) * (xmin ^ m * (xmin + 1) ^ m) := by ring
    have hrhs_eq : (3 ^ K * (xmin + 1) ^ m) * (xmin ^ m * 2 ^ p_hi) =
        (3 ^ K * 2 ^ p_hi) * (xmin ^ m * (xmin + 1) ^ m) := by ring
    rw [hlhs_eq, hrhs_eq] at hsub1
    exact (Nat.mul_lt_mul_right (by positivity)).mp hsub1
  have hpk_lt : p_lo * K < q_lo * N := by
    have hpow : 2 ^ (p_lo * K) < 2 ^ (q_lo * N) := by
      calc
        2 ^ (p_lo * K) = (2 ^ p_lo) ^ K := by rw [pow_mul]
        _ < (3 ^ q_lo) ^ K := Nat.pow_lt_pow_left h_lo (by omega)
        _ = (3 ^ K) ^ q_lo := by rw [← pow_mul, mul_comm q_lo K, pow_mul]
        _ < (2 ^ N) ^ q_lo := Nat.pow_lt_pow_left h3_lt_2 (by omega)
        _ = 2 ^ (q_lo * N) := by rw [← pow_mul, mul_comm q_lo N]
    by_contra hle
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hle)
    omega
  set β := q_lo * N - p_lo * K
  have hβ1 : 1 ≤ β := by omega
  have hqN_lt : q_hi * N < p_hi * K := by
    by_contra hle
    have hpK_le : p_hi * K ≤ q_hi * N := Nat.le_of_not_lt hle
    set a := q_hi * N - p_hi * K
    have ha_eq : a + p_hi * K = q_hi * N := Nat.sub_add_cancel hpK_le
    have hβ_eq : β + p_lo * K = q_lo * N := Nat.sub_add_cancel (Nat.le_of_lt hpk_lt)
    have hKa : K + a * q_lo = β * q_hi := by
      have h1 : (K + a * q_lo) + p_hi * q_lo * K = q_hi * q_lo * N + K := by
        calc
          K + a * q_lo + p_hi * q_lo * K = K + (a + p_hi * K) * q_lo := by ring
          _ = q_hi * q_lo * N + K := by
              rw [ha_eq]
              ring
      have h2 : β * q_hi + p_lo * q_hi * K = q_lo * N * q_hi := by
        calc
          β * q_hi + p_lo * q_hi * K = (β + p_lo * K) * q_hi := by ring
          _ = q_lo * N * q_hi := by rw [hβ_eq]
      rw [h_farey] at h1
      have h1' : K + a * q_lo + (p_lo * q_hi * K + K) = q_hi * q_lo * N + K := by
        simpa [add_mul, one_mul] using h1
      have h1'' : K + a * q_lo + p_lo * q_hi * K = q_hi * q_lo * N := by omega
      have hcomm : q_lo * N * q_hi = q_hi * q_lo * N := by ring
      omega
    have hNa : N + a * p_lo = β * p_hi := by
      have h1 : (N + a * p_lo) + p_hi * K * p_lo = N + q_hi * N * p_lo := by
        calc
          N + a * p_lo + p_hi * K * p_lo = N + (a + p_hi * K) * p_lo := by ring
          _ = N + q_hi * N * p_lo := by rw [ha_eq]
      have h2 : β * p_hi + p_lo * K * p_hi = p_hi * q_lo * N := by
        calc
          β * p_hi + p_lo * K * p_hi = (β + p_lo * K) * p_hi := by ring
          _ = p_hi * q_lo * N := by
              rw [hβ_eq]
              ring
      rw [h_farey] at h2
      have h2' : β * p_hi + p_lo * K * p_hi = p_lo * q_hi * N + N := by
        simpa [add_mul, one_mul] using h2
      have hcomm1 : p_hi * K * p_lo = p_lo * K * p_hi := by ring
      have hcomm2 : q_hi * N * p_lo = p_lo * q_hi * N := by ring
      omega
    have h2a_le_3a : 2 ^ (a * p_lo) ≤ 3 ^ (a * q_lo) := by
      rw [mul_comm a p_lo, mul_comm a q_lo, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt h_lo) a
    have h3b_le_2b : 3 ^ ((β - 1) * q_hi) ≤ 2 ^ ((β - 1) * p_hi) := by
      rw [mul_comm (β - 1) q_hi, mul_comm (β - 1) p_hi, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt h_hi_strict) (β - 1)
    have hlt_pow :
        (2 ^ N * 3 ^ q_hi) * (2 ^ (a * p_lo) * 3 ^ ((β - 1) * q_hi)) <
          (3 ^ K * 2 ^ p_hi) * (3 ^ (a * q_lo) * 2 ^ ((β - 1) * p_hi)) := by
      calc
        (2 ^ N * 3 ^ q_hi) * (2 ^ (a * p_lo) * 3 ^ ((β - 1) * q_hi))
          < (3 ^ K * 2 ^ p_hi) * (2 ^ (a * p_lo) * 3 ^ ((β - 1) * q_hi)) :=
            Nat.mul_lt_mul_of_pos_right h2N3q (by positivity)
        _ ≤ (3 ^ K * 2 ^ p_hi) * (3 ^ (a * q_lo) * 2 ^ ((β - 1) * p_hi)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2a_le_3a h3b_le_2b)
    have hpow_l :
        (2 ^ N * 3 ^ q_hi) * (2 ^ (a * p_lo) * 3 ^ ((β - 1) * q_hi)) =
          2 ^ (β * p_hi) * 3 ^ (β * q_hi) := by
      have hq_exp : q_hi + (β - 1) * q_hi = β * q_hi := by
        calc
          q_hi + (β - 1) * q_hi = (1 + (β - 1)) * q_hi := by ring
          _ = β * q_hi := by
            congr 1
            omega
      calc
        (2 ^ N * 3 ^ q_hi) * (2 ^ (a * p_lo) * 3 ^ ((β - 1) * q_hi))
          = (2 ^ N * 2 ^ (a * p_lo)) * (3 ^ q_hi * 3 ^ ((β - 1) * q_hi)) := by ring
        _ = 2 ^ (N + a * p_lo) * 3 ^ (q_hi + (β - 1) * q_hi) := by
            rw [← pow_add, ← pow_add]
        _ = 2 ^ (β * p_hi) * 3 ^ (β * q_hi) := by rw [hNa, hq_exp]
    have hpow_r :
        (3 ^ K * 2 ^ p_hi) * (3 ^ (a * q_lo) * 2 ^ ((β - 1) * p_hi)) =
          2 ^ (β * p_hi) * 3 ^ (β * q_hi) := by
      have hp_exp : p_hi + (β - 1) * p_hi = β * p_hi := by
        calc
          p_hi + (β - 1) * p_hi = (1 + (β - 1)) * p_hi := by ring
          _ = β * p_hi := by
            congr 1
            omega
      calc
        (3 ^ K * 2 ^ p_hi) * (3 ^ (a * q_lo) * 2 ^ ((β - 1) * p_hi))
          = (2 ^ p_hi * 2 ^ ((β - 1) * p_hi)) * (3 ^ K * 3 ^ (a * q_lo)) := by ring
        _ = 2 ^ (p_hi + (β - 1) * p_hi) * 3 ^ (K + a * q_lo) := by
            rw [← pow_add, ← pow_add]
        _ = 2 ^ (β * p_hi) * 3 ^ (β * q_hi) := by rw [hp_exp, hKa]
    rw [hpow_l, hpow_r] at hlt_pow
    omega
  exact farey_elim_K h_farey hpk_lt hqN_lt

private lemma collatzT_iter_one_mem (k : ℕ) : collatzT^[k] 1 = 1 ∨ collatzT^[k] 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right
      rw [h]
      decide
    · left
      rw [h]
      decide

private lemma reachesOne_periodic_mem_one_two {z P : ℕ} (hP : 1 ≤ P)
    (hcyc : collatzT^[P] z = z) (hr : CollatzReachesOne z) :
    z = 1 ∨ z = 2 := by
  rcases hr with ⟨u, hu⟩
  have hmul : ∀ c : ℕ, collatzT^[c * P] z = z := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hcyc]
  have hge : u ≤ (u + 1) * P := by nlinarith
  have hiter := hmul (u + 1)
  have hsplit : (u + 1) * P = ((u + 1) * P - u) + u := by omega
  rw [hsplit, Function.iterate_add_apply, hu] at hiter
  rw [← hiter]
  exact collatzT_iter_one_mem _

private lemma reaches_next_in_mcycle {m : ℕ} {x r s : Fin m → ℕ} (hc : IsMCycle m x r s)
    (i : Fin m) : ∀ d : ℕ,
      ∃ t : ℕ, (d = 0 ∨ 1 ≤ t) ∧
        collatzT^[t] (x i) = x ⟨(i.val + d) % m, Nat.mod_lt _ hc.hm⟩ := by
  intro d
  induction d with
  | zero =>
    refine ⟨0, Or.inl rfl, ?_⟩
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    rcases ih with ⟨t, _, ht⟩
    let j : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ hc.hm⟩
    refine ⟨(s j + r j) + t, Or.inr ?_, ?_⟩
    · have hj : 1 ≤ r j := hc.hr j
      omega
    · rw [Function.iterate_add_apply, ht, Function.iterate_add_apply, hc.transition j]
      congr 1
      ext
      simp only [j, Nat.mod_add_mod, add_assoc]

private lemma mcycle_not_reachesOne_all {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∀ i : Fin m, ¬ CollatzReachesOne (x i) := by
  intro i hri
  rcases reaches_next_in_mcycle hc i m with ⟨P, hP_pos, hP⟩
  have hP1 : 1 ≤ P := by
    rcases hP_pos with h0 | h1
    · have := hc.hm
      omega
    · exact h1
  have hmodP : (i.val + m) % m = i.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hcyc : collatzT^[P] (x i) = x i := by
    rw [hP]
    congr 1
    ext
    exact hmodP
  have hx_12 : x i = 1 ∨ x i = 2 := reachesOne_periodic_mem_one_two hP1 hcyc hri
  rcases reaches_next_in_mcycle hc i (m - i.val) with ⟨t0, _, ht0⟩
  have hmod0 : (i.val + (m - i.val)) % m = 0 := by
    have : i.val + (m - i.val) = m := by omega
    rw [this, Nat.mod_self]
  have hreach0 : collatzT^[t0] (x i) = x ⟨0, hc.hm⟩ := by
    rw [ht0]
    congr 1
    ext
    exact hmod0
  have hx0_12 : x ⟨0, hc.hm⟩ = 1 ∨ x ⟨0, hc.hm⟩ = 2 := by
    rw [← hreach0]
    rcases hx_12 with h1 | h2
    · rw [h1]
      exact collatzT_iter_one_mem t0
    · have h21 : collatzT^[1] 1 = 2 := by decide
      rw [h2, ← h21, ← Function.iterate_add_apply]
      exact collatzT_iter_one_mem (t0 + 1)
  apply hnt
  rcases hx0_12 with h1 | h2
  · exact ⟨0, by simp [h1]⟩
  · exact ⟨1, by
      rw [h2]
      decide⟩

private lemma mcycle_min_ge_100352 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    ∀ i : Fin m, 100352 ≤ x i := by
  intro i
  by_contra hlt
  have hxi_lt : x i < 100352 := Nat.lt_of_not_le hlt
  exact mcycle_not_reachesOne_all hc hnt i (collatzReachesOne_lt_100352 (x i) (hc.hx i) hxi_lt)

private lemma pow_ratio_mono {m K p q : ℕ} (hmK : m ≤ K)
    (hK : 100353 ^ K * 3 ^ q ≤ 100352 ^ K * 2 ^ p) :
    100353 ^ m * 3 ^ q ≤ 100352 ^ m * 2 ^ p := by
  have h1 : (100353 ^ m * 3 ^ q) * 100353 ^ (K - m) = 100353 ^ K * 3 ^ q := by
    have hsplit : 100353 ^ K = 100353 ^ m * 100353 ^ (K - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmK]
    rw [hsplit]
    ring
  have h2 : 100352 ^ K * 2 ^ p ≤ (100352 ^ m * 2 ^ p) * 100353 ^ (K - m) := by
    have hsplit : 100352 ^ K = 100352 ^ m * 100352 ^ (K - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmK]
    have hmono : 100352 ^ (K - m) ≤ 100353 ^ (K - m) := Nat.pow_le_pow_left (by omega) _
    rw [hsplit]
    calc
      100352 ^ m * 100352 ^ (K - m) * 2 ^ p
        = (100352 ^ m * 2 ^ p) * 100352 ^ (K - m) := by ring
      _ ≤ (100352 ^ m * 2 ^ p) * 100353 ^ (K - m) := Nat.mul_le_mul_left _ hmono
  have hpos : 0 < 100353 ^ (K - m) := by positivity
  exact Nat.le_of_mul_le_mul_right (le_trans (le_trans h1.le hK) h2) hpos

/-- Unconditional Simons-de Weger (2005) bound for `m ≤ 93`: any non-trivial `m`-cycle
with `1 ≤ m ≤ 93` has at least `2301` odd steps and `3647` compressed steps. -/
theorem simons_de_weger_mcycle_le_93 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm93 : m ≤ 93) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    2301 ≤ mCycleOddSteps r ∧ 3647 ≤ mCycleLen r s := by
  have hmin := mcycle_min_ge_100352 hc hnt
  have h_lo : 2 ^ 1054 < 3 ^ 665 :=
    pow_lt_pow_of_fastPow (fuel := 12) (by decide) (by decide) (by rfl)
  have h_farey : 2593 * 665 = 1054 * 1636 + 1 := by norm_num
  have hK93 : 100353 ^ 93 * 3 ^ 1636 ≤ 100352 ^ 93 * 2 ^ 2593 :=
    mul_pow_le_mul_pow_of_fastPow (fuel := 13)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have h_hi : (100352 + 1) ^ m * 3 ^ 1636 ≤ 100352 ^ m * 2 ^ 2593 :=
    pow_ratio_mono hm93 hK93
  exact simons_de_weger_farey_bound hc (by omega) hmin (by omega) (by omega) h_lo h_farey h_hi

/-- Unconditional Simons-de Weger (2005) bound for `m ≤ 6`: any non-trivial `m`-cycle
with `1 ≤ m ≤ 6` has at least `15601` odd steps and `24727` compressed steps. -/
theorem simons_de_weger_mcycle_le_6 {m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsMCycle m x r s) (hm6 : m ≤ 6) (hnt : ¬ CollatzReachesOne (x ⟨0, hc.hm⟩)) :
    15601 ≤ mCycleOddSteps r ∧ 24727 ≤ mCycleLen r s := by
  have hmin := mcycle_min_ge_100352 hc hnt
  have h_lo : 2 ^ 1054 < 3 ^ 665 :=
    pow_lt_pow_of_fastPow (fuel := 12) (by decide) (by decide) (by rfl)
  have h_farey : 23673 * 665 = 1054 * 14936 + 1 := by norm_num
  have hK6 : 100353 ^ 6 * 3 ^ 14936 ≤ 100352 ^ 6 * 2 ^ 23673 :=
    mul_pow_le_mul_pow_of_fastPow (fuel := 16)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have h_hi : (100352 + 1) ^ m * 3 ^ 14936 ≤ 100352 ^ m * 2 ^ 23673 :=
    pow_ratio_mono hm6 hK6
  exact simons_de_weger_farey_bound hc (by omega) hmin (by omega) (by omega) h_lo h_farey h_hi

private lemma isMCycleOfOneCircuit {x a b : ℕ} (hc : IsOneCircuit x a b) :
    IsMCycle 1 (fun _ => x) (fun _ => a) (fun _ => b) where
  hm := le_refl 1
  hx _ := hc.hx
  hr _ := hc.ha
  hs _ := hc.hb
  odd_steps _ := hc.odd_steps
  even_steps _ := hc.even_steps
  transition _ := hc.period

private lemma steiner_not_reachesOne_of_nontrivial {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) : ¬ CollatzReachesOne x := by
  intro hr
  have hP : 1 ≤ b + a := by
    have := hc.ha
    have := hc.hb
    omega
  have hcyc : collatzT^[b + a] x = x := by
    rw [Function.iterate_add_apply, hc.period]
  have hx12 : x = 1 ∨ x = 2 := reachesOne_periodic_mem_one_two hP hcyc hr
  have hx_odd : x % 2 = 1 := by simpa using hc.odd_steps 0 hc.ha
  have hx1 : x = 1 := by omega
  have hab : a = 1 ∧ b = 1 := (steiner_trivial_iff hc).mp hx1
  rcases hnt with hx_ne | ha_ne
  · exact hx_ne hx1
  · exact ha_ne hab.1

/-- Unconditional Steiner (1977) + Simons-de Weger 1-circuit lower bound: any non-trivial
1-circuit `(x, a, b)` must satisfy `47468 ≤ a` and `75235 ≤ a + b` (`95x` past `a ≤ 500`). -/
theorem steiner_nontrivial_1circuit_ge_47468 {x a b : ℕ} (hc : IsOneCircuit x a b)
    (hnt : x ≠ 1 ∨ a ≠ 1) :
    47468 ≤ a ∧ 75235 ≤ a + b := by
  have hm := isMCycleOfOneCircuit hc
  have hnr : ¬ CollatzReachesOne x := steiner_not_reachesOne_of_nontrivial hc hnt
  have hmin : ∀ i : Fin 1, 100352 ≤ (fun _ => x) i := mcycle_min_ge_100352 hm hnr
  have h_lo : 2 ^ 50508 < 3 ^ 31867 :=
    pow_lt_pow_of_fastPow (fuel := 17) (by decide) (by decide) (by rfl)
  have h_farey : 24727 * 31867 = 50508 * 15601 + 1 := by norm_num
  have h_hi : (100352 + 1) ^ 1 * 3 ^ 15601 ≤ 100352 ^ 1 * 2 ^ 24727 :=
    mul_pow_le_mul_pow_of_fastPow (fuel := 16)
      (by decide) (by decide) (by decide) (by decide) (by rfl)
  have hres := simons_de_weger_farey_bound hm (by omega) hmin (by omega) (by omega)
    h_lo h_farey h_hi
  simpa [mCycleOddSteps, mCycleLen] using hres

end CollatzLab

end
