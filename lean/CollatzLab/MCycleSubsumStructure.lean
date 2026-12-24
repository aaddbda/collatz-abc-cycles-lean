/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.FourTermExceptionCycle
import all CollatzLab.EffectiveABCCycle
import all CollatzLab.GenCollatzCycle
import all CollatzLab.SimonsDeWeger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Primitive `m`-Cycle Reduction and Unconditional 2-Term Subsum Exclusion

This module strengthens the generalized `3x+d` cycle analysis of `GenCollatzCycle`,
`EffectiveABCCycle`, and `FourTermExceptionCycle` in three ways (**zero custom axioms**,
**zero `sorry`**, **zero `native_decide`**):

1. **Primitive `m`-cycle reduction**: For any odd `g` and odd `d'`, `genCollatzT` commutes with
   multiplication by `g` along arbitrary iterates (`genCollatzT_mul_odd`,
   `genCollatzT_iter_mul_odd`). In any `IsGenMCycle d m x r s`, `g := gcd(x₀, d)` divides every
   valley `x i` (`genMCycle_gcd_dvd_all`), and dividing `(d, x)` by `g` yields a primitive
   `IsGenMCycle (d / g) m (fun i => x i / g) r s` with `Coprime (x₀ / g) (d / g)`
   (`isGenMCycle_div_gcd`). When `Coprime x₀ d`, the associated `(2m+2)`-term tuple (and the
   4-term 1-circuit tuple) has exact `gcd = 1` (`genMCycleTuple_gcd_eq_one_of_coprime`,
   `genOneCircuitTuple_gcd_eq_one_of_coprime`).
2. **Unconditional all-`m` vanishing subsum exclusion**:
   - Pairwise 2-term exclusion (`genMCycleTuple_no_two_term_subsum`) and nonzero `x₀`-block
     (`genMCycleTuple_x_block_ne_zero`);
   - Exact 2-adic valuation profile `genMCycleV2` (`genMCycleTuple_v2_exact`), unique collision
     at `{1, 2}` (`genMCycleV2_eq_zero_iff`, `genMCycleV2_eq_imp_one_two`), and **full-size
     exclusion of all non-empty proper vanishing subsums** (`1 ≤ |S| ≤ 2m+1`):
     `genMCycleTuple_no_proper_vanishing_subsum` and its `m = 1` 4-term corollary
     `genOneCircuitTuple_no_proper_vanishing_subsum` (all 14 non-empty proper subsets).
3. **Sharpened primitive height and conditional bounds** (eliminating the `- log d` loss):
   `genMCycle_height_lb_primitive`, `gen_mcycle_len_bound_primitive_of_sharp_higher_abc`,
   `genOneCircuit_height_lb_primitive`, and
   `gen_one_circuit_bound_primitive_of_fourTerm_outside_diag_conic12_and_hi`.

**Academic boundary**: As of 2026-12-24, `openai/math` Family 383 has compiled zero-`sorry` in
Lean 4 but remains pending full traditional human peer review. All conditional height/length bounds
below remain pure `Prop`-parameterized reductions.
-/

public section

namespace CollatzLab

/-! ## 1. Odd Scaling Invariance and Primitive `m`-Cycle Reduction -/

private lemma three_pow_mod2' (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- For odd `g` and odd `d'`, `genCollatzT` commutes with scaling by `g`. -/
theorem genCollatzT_mul_odd {g d' n' : ℕ} (hg : g % 2 = 1) (hd' : d' % 2 = 1) :
    genCollatzT (g * d') (g * n') = g * genCollatzT d' n' := by
  have hmod : (g * n') % 2 = n' % 2 := by rw [Nat.mul_mod, hg, one_mul, Nat.mod_mod]
  by_cases hn : n' % 2 = 0
  · have hgn : (g * n') % 2 = 0 := by rw [hmod, hn]
    have hq : n' = 2 * (n' / 2) := by omega
    simp only [genCollatzT, hgn, hn, ↓reduceIte]
    have hgq : g * n' = 2 * (g * (n' / 2)) := by
      conv_lhs => rw [hq]
      ring
    rw [hgq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have hn1 : n' % 2 = 1 := by omega
    have hgn1 : (g * n') % 2 = 1 := by rw [hmod, hn1]
    have hgd' : (g * d') % 2 = 1 := by rw [Nat.mul_mod, hg, hd']
    have h1 := genCollatzT_odd hgd' hgn1
    have h2 := genCollatzT_odd hd' hn1
    have h3 : 2 * genCollatzT (g * d') (g * n') = 2 * (g * genCollatzT d' n') := by
      calc
        2 * genCollatzT (g * d') (g * n') = 3 * (g * n') + g * d' := h1
        _ = g * (3 * n' + d') := by ring
        _ = g * (2 * genCollatzT d' n') := by rw [← h2]
        _ = 2 * (g * genCollatzT d' n') := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h3

/-- Iterated odd scaling invariance of `genCollatzT`. -/
theorem genCollatzT_iter_mul_odd {g d' : ℕ} (hg : g % 2 = 1) (hd' : d' % 2 = 1)
    (k n' : ℕ) :
    (genCollatzT (g * d'))^[k] (g * n') = g * (genCollatzT d')^[k] n' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      genCollatzT_mul_odd hg hd']

/-- In any generalized `3x+d` `m`-cycle, `g := gcd(x₀, d)` divides every valley. -/
theorem genMCycle_gcd_dvd_all {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin m) :
    Nat.gcd (x ⟨0, hc.hm⟩) d ∣ x i := by
  set g := Nat.gcd (x ⟨0, hc.hm⟩) d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hg_odd : g % 2 = 1 := by
    rcases hg_dvd_d with ⟨c, hc_eq⟩
    have := hc.hd
    rw [hc_eq, Nat.mul_mod] at this
    by_contra h
    have hg0 : g % 2 = 0 := by omega
    rw [hg0, zero_mul] at this
    omega
  have hg_cop2 : ∀ e : ℕ, Nat.Coprime g (2 ^ e) := fun e => by
    have h2 : Nat.Coprime g 2 := (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hg_odd)
    exact h2.pow_right e
  suffices h : ∀ k (hk : k < m), g ∣ x ⟨k, hk⟩ from h i.val i.isLt
  intro k hk
  induction k with
  | zero => exact Nat.gcd_dvd_left _ _
  | succ k ih =>
    have hprev : g ∣ x ⟨k, by omega⟩ := ih (by omega)
    have hblk := gen_mcycle_block_eq hc ⟨k, by omega⟩
    have hmod : (⟨(k + 1) % m, Nat.mod_lt _ hc.hm⟩ : Fin m) = ⟨k + 1, hk⟩ := by
      ext; exact Nat.mod_eq_of_lt hk
    dsimp only at hblk
    rw [hmod] at hblk
    have hrhs :
        g ∣ 3 ^ (r ⟨k, by omega⟩) * x ⟨k, by omega⟩ + d * 3 ^ (r ⟨k, by omega⟩) :=
      dvd_add (dvd_mul_of_dvd_right hprev _) (dvd_mul_of_dvd_left hg_dvd_d _)
    have hlhs : g ∣ 2 ^ (r ⟨k, by omega⟩ + s ⟨k, by omega⟩) * x ⟨k + 1, hk⟩ +
        d * 2 ^ (r ⟨k, by omega⟩) := by
      rwa [hblk]
    have hd2 : g ∣ d * 2 ^ (r ⟨k, by omega⟩) := dvd_mul_of_dvd_left hg_dvd_d _
    have hmul : g ∣ 2 ^ (r ⟨k, by omega⟩ + s ⟨k, by omega⟩) * x ⟨k + 1, hk⟩ :=
      (Nat.dvd_add_left hd2).mp hlhs
    exact (hg_cop2 (r ⟨k, by omega⟩ + s ⟨k, by omega⟩)).dvd_of_dvd_mul_left hmul

/-- Dividing `d` and every valley `x i` of a generalized `3x+d` `m`-cycle by `g = gcd(x₀, d)`
produces a primitive generalized `(3x + d/g)` `m`-cycle with identical `(r, s)`. -/
theorem isGenMCycle_div_gcd {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    let g := Nat.gcd (x ⟨0, hc.hm⟩) d
    IsGenMCycle (d / g) m (fun i => x i / g) r s ∧
      Nat.Coprime (x ⟨0, hc.hm⟩ / g) (d / g) := by
  set g := Nat.gcd (x ⟨0, hc.hm⟩) d
  have hd_pos : 0 < d := by have := hc.hd; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
  have hx_eq : ∀ i : Fin m, g * (x i / g) = x i := fun i =>
    Nat.mul_div_cancel' (genMCycle_gcd_dvd_all hc i)
  have hg_odd : g % 2 = 1 := by
    have := hc.hd
    rw [← hd_eq, Nat.mul_mod] at this
    by_contra h
    have hg0 : g % 2 = 0 := by omega
    rw [hg0, zero_mul] at this
    omega
  have hd'_odd : (d / g) % 2 = 1 := by
    have := hc.hd
    rw [← hd_eq, Nat.mul_mod, hg_odd, one_mul, Nat.mod_mod] at this
    exact this
  have hmod_mul : ∀ y : ℕ, (g * y) % 2 = y % 2 := fun y => by
    rw [Nat.mul_mod, hg_odd, one_mul, Nat.mod_mod]
  have hcyc : IsGenMCycle (d / g) m (fun i => x i / g) r s :=
    { hd := hd'_odd
      hm := hc.hm
      hx := fun i => by
        have h1 := hc.hx i
        rw [← hx_eq i] at h1
        by_contra h0
        have : x i / g = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at h1; omega
      hr := hc.hr
      hs := hc.hs
      odd_steps := fun i j hj => by
        have h1 := hc.odd_steps i j hj
        rw [← hd_eq, ← hx_eq i, genCollatzT_iter_mul_odd hg_odd hd'_odd, hmod_mul] at h1
        exact h1
      even_steps := fun i j hj => by
        have h1 := hc.even_steps i j hj
        rw [← hd_eq, ← hx_eq i, genCollatzT_iter_mul_odd hg_odd hd'_odd,
          genCollatzT_iter_mul_odd hg_odd hd'_odd, hmod_mul] at h1
        exact h1
      transition := fun i => by
        have h1 := hc.transition i
        have h2 : g * (genCollatzT (d / g))^[s i] ((genCollatzT (d / g))^[r i] (x i / g)) =
            g * (x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ / g) := by
          calc
            g * (genCollatzT (d / g))^[s i] ((genCollatzT (d / g))^[r i] (x i / g))
              = (genCollatzT (g * (d / g)))^[s i]
                  ((genCollatzT (g * (d / g)))^[r i] (g * (x i / g))) := by
                  rw [genCollatzT_iter_mul_odd hg_odd hd'_odd,
                    genCollatzT_iter_mul_odd hg_odd hd'_odd]
            _ = (genCollatzT d)^[s i] ((genCollatzT d)^[r i] (x i)) := by
                  rw [hd_eq, hx_eq i]
            _ = x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ := h1
            _ = g * (x ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩ / g) :=
                  (hx_eq ⟨(i.val + 1) % m, Nat.mod_lt _ hc.hm⟩).symm
        exact Nat.eq_of_mul_eq_mul_left hg_pos h2 }
  exact ⟨hcyc, Nat.coprime_div_gcd_div_gcd hg_pos⟩

/-- For a primitive generalized `3x+d` `m`-cycle (`Coprime x₀ d`), the gcd of all entries of
`genMCycleTuple` equals `1` exactly. -/
theorem genMCycleTuple_gcd_eq_one_of_coprime {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (hcop : Nat.Coprime (x ⟨0, hc.hm⟩) d) :
    (Finset.univ.gcd (genMCycleTuple d m hc.hm x r s)).natAbs = 1 := by
  set a := genMCycleTuple d m hc.hm x r s
  set g := (Finset.univ.gcd a).natAbs
  have hgd : g ∣ d := genMCycleTuple_gcd_dvd hc
  have hg0_int : (g : ℤ) ∣ a ⟨0, by omega⟩ :=
    Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ _)))
  have hg1_int : (g : ℤ) ∣ a ⟨1, by omega⟩ :=
    Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ _)))
  have hval0 : (a ⟨0, by omega⟩).natAbs = 2 ^ mCycleLen r s * x ⟨0, hc.hm⟩ := by
    simp only [a, genMCycleTuple, ↓reduceIte]
    exact Int.natAbs_natCast _
  have hval1 : (a ⟨1, by omega⟩).natAbs = 3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ := by
    simp only [a, genMCycleTuple, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Int.natAbs_neg]
    exact Int.natAbs_natCast _
  have hg0 : g ∣ 2 ^ mCycleLen r s * x ⟨0, hc.hm⟩ := by
    rw [← hval0]; exact Int.natCast_dvd.mp hg0_int
  have hg1 : g ∣ 3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ := by
    rw [← hval1]; exact Int.natCast_dvd.mp hg1_int
  have hgx : g ∣ x ⟨0, hc.hm⟩ := by
    have h := Nat.dvd_gcd hg0 hg1
    have hcop23 : Nat.Coprime (2 ^ mCycleLen r s) (3 ^ mCycleOddSteps r) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    rw [Nat.gcd_mul_right, hcop23.gcd_eq_one, one_mul] at h
    exact h
  have hg1' : g ∣ 1 := by
    have h := Nat.dvd_gcd hgx hgd
    rwa [hcop.gcd_eq_one] at h
  exact Nat.dvd_one.mp hg1'

/-- For a primitive generalized `3x+d` `1`-circuit (`Coprime x d`), the gcd of all entries of
`genOneCircuitTuple` equals `1` exactly. -/
theorem genOneCircuitTuple_gcd_eq_one_of_coprime {d x n b : ℕ}
    (_hc : IsGenOneCircuit d x n b) (hcop : Nat.Coprime x d) :
    (Finset.univ.gcd (genOneCircuitTuple d x n b)).natAbs = 1 := by
  set a := genOneCircuitTuple d x n b
  set g := (Finset.univ.gcd a).natAbs
  have hdvd : ∀ i : Fin 4, g ∣ (a i).natAbs := fun i =>
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hg0 : g ∣ 2 ^ (n + b) * x := by
    have h := hdvd 0
    change g ∣ ((2 ^ (n + b) * x : ℕ) : ℤ).natAbs at h
    rwa [Int.natAbs_natCast] at h
  have hg1 : g ∣ 3 ^ n * x := by
    have h := hdvd 1
    change g ∣ (-((3 ^ n * x : ℕ) : ℤ)).natAbs at h
    rwa [Int.natAbs_neg, Int.natAbs_natCast] at h
  have hg2 : g ∣ d * 3 ^ n := by
    have h := hdvd 2
    change g ∣ (-((d * 3 ^ n : ℕ) : ℤ)).natAbs at h
    rwa [Int.natAbs_neg, Int.natAbs_natCast] at h
  have hg3 : g ∣ d * 2 ^ n := by
    have h := hdvd 3
    change g ∣ ((d * 2 ^ n : ℕ) : ℤ).natAbs at h
    rwa [Int.natAbs_natCast] at h
  have hgx : g ∣ x := by
    have h := Nat.dvd_gcd hg0 hg1
    have hc23 : Nat.Coprime (2 ^ (n + b)) (3 ^ n) := (by decide : Nat.Coprime 2 3).pow _ _
    rw [Nat.gcd_mul_right, hc23.gcd_eq_one, one_mul] at h
    exact h
  have hgd : g ∣ d := by
    have h := Nat.dvd_gcd hg2 hg3
    have hc32 : Nat.Coprime (3 ^ n) (2 ^ n) := (by decide : Nat.Coprime 3 2).pow _ _
    rw [Nat.gcd_mul_left, hc32.gcd_eq_one, mul_one] at h
    exact h
  exact Nat.dvd_one.mp (by have h := Nat.dvd_gcd hgx hgd; rwa [hcop.gcd_eq_one] at h)

/-! ## 2. Unconditional All-`m` Exclusion of Vanishing 2-Term Subsums -/

/-- For every generalized `3x+d` `m`-cycle, `3 ^ K < 2 ^ L`. -/
theorem gen_mcycle_three_pow_lt_two_pow {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    3 ^ mCycleOddSteps r < 2 ^ mCycleLen r s :=
  (gen_mcycle_prod_bounds hc (by decide : 1 ≤ 1) hc.hx).1

private lemma eq_of_pow_three_mul_pow_two {a1 b1 a2 b2 : ℕ}
    (h : 3 ^ a1 * 2 ^ b1 = 3 ^ a2 * 2 ^ b2) : a1 = a2 ∧ b1 = b2 := by
  have hcop : ∀ u v : ℕ, Nat.Coprime (3 ^ u) (2 ^ v) := fun u v =>
    (by decide : Nat.Coprime 3 2).pow u v
  have ha : a1 = a2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 3 ^ a1 * 2 ^ b1 = 3 ^ a1 * (3 ^ (a2 - a1) * 2 ^ b2) := by
        calc
          3 ^ a1 * 2 ^ b1 = 3 ^ a2 * 2 ^ b2 := h
          _ = 3 ^ (a1 + (a2 - a1)) * 2 ^ b2 := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
          _ = 3 ^ a1 * (3 ^ (a2 - a1) * 2 ^ b2) := by rw [pow_add, mul_assoc]
      have hcan := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a1) h1
      have h3dvd : 3 ∣ 2 ^ b1 := by
        rw [hcan]
        exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
      omega
    · have h1 : 3 ^ a2 * (3 ^ (a1 - a2) * 2 ^ b1) = 3 ^ a2 * 2 ^ b2 := by
        calc
          3 ^ a2 * (3 ^ (a1 - a2) * 2 ^ b1) = 3 ^ (a2 + (a1 - a2)) * 2 ^ b1 := by
            rw [pow_add, mul_assoc]
          _ = 3 ^ a1 * 2 ^ b1 := by rw [Nat.add_sub_of_le (le_of_lt hgt)]
          _ = 3 ^ a2 * 2 ^ b2 := h
      have hcan := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a2) h1
      have h3dvd : 3 ∣ 2 ^ b2 := by
        rw [← hcan]
        exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
      omega
  subst ha
  have hb_pow : 2 ^ b1 = 2 ^ b2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a1) h
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) hb_pow⟩

private lemma genMCycleB_add_block_le {m : ℕ} (r s : Fin m → ℕ) (j : Fin m) :
    genMCycleB r s j + (r j + s j) ≤ mCycleLen r s := by
  have hsub : insert j (Finset.univ.filter (fun t : Fin m => t.val < j.val)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnot : j ∉ Finset.univ.filter (fun t : Fin m => t.val < j.val) := by simp
  calc
    genMCycleB r s j + (r j + s j)
      = ∑ t ∈ insert j (Finset.univ.filter (fun t : Fin m => t.val < j.val)), (r t + s t) := by
          rw [Finset.sum_insert hnot, genMCycleB, add_comm]
    _ ≤ ∑ t : Fin m, (r t + s t) := Finset.sum_le_sum_of_subset hsub
    _ = mCycleLen r s := rfl

private lemma genMCycleA_anti {m : ℕ} (r : Fin m → ℕ) {j j' : Fin m}
    (hle : j.val ≤ j'.val) :
    genMCycleA r j' ≤ genMCycleA r j := by
  refine Finset.sum_le_sum_of_subset fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  omega

private lemma genMCycleB_step_le {m : ℕ} (r s : Fin m → ℕ) {j j' : Fin m}
    (hlt : j'.val < j.val) :
    genMCycleB r s j' + (r j' + s j') ≤ genMCycleB r s j := by
  have hnot : j' ∉ Finset.univ.filter (fun t : Fin m => t.val < j'.val) := by simp
  have hsub : insert j' (Finset.univ.filter (fun t : Fin m => t.val < j'.val)) ⊆
      Finset.univ.filter (fun t : Fin m => t.val < j.val) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | h
    · exact hlt
    · omega
  calc
    genMCycleB r s j' + (r j' + s j')
      = ∑ t ∈ insert j' (Finset.univ.filter (fun t : Fin m => t.val < j'.val)),
          (r t + s t) := by
          rw [Finset.sum_insert hnot, genMCycleB, add_comm]
    _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < j.val), (r t + s t) :=
          Finset.sum_le_sum_of_subset hsub
    _ = genMCycleB r s j := rfl

private lemma no_subsum_pos_neg {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) {p q : Fin (2 * m + 2)}
    (hp : p.val = 0 ∨ 2 + m ≤ p.val) (hq : q.val = 1 ∨ (2 ≤ q.val ∧ q.val < 2 + m)) :
    genMCycleTuple d m hc.hm x r s p + genMCycleTuple d m hc.hm x r s q ≠ 0 := by
  set a := genMCycleTuple d m hc.hm x r s
  have hm := hc.hm
  have hd_pos : 0 < d := by have := hc.hd; omega
  have hx0_odd : x ⟨0, hm⟩ % 2 = 1 := by
    simpa using hc.odd_steps ⟨0, hm⟩ 0 (hc.hr ⟨0, hm⟩)
  intro hsum
  rcases hp with hp0 | hpB <;> rcases hq with hq1 | ⟨hq2, hqA⟩
  · -- Case (0, 1): 2^L * x0 = 3^K * x0
    have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
    have hq_eq : q = ⟨1, by omega⟩ := Fin.ext hq1
    rw [hp_eq, hq_eq] at hsum
    simp only [a, genMCycleTuple, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hsum
    have hZ : ((2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℕ) : ℤ) =
        ((3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℕ) : ℤ) := by linarith
    have hN : 2 ^ mCycleLen r s * x ⟨0, hm⟩ = 3 ^ mCycleOddSteps r * x ⟨0, hm⟩ := by
      exact_mod_cast hZ
    have heq := Nat.eq_of_mul_eq_mul_right (hc.hx ⟨0, hm⟩) hN
    have hlt := gen_mcycle_three_pow_lt_two_pow hc
    omega
  · -- Case (0, 2+j): 2^L * x0 = d * 3^(A_j + r_j) * 2^(B_j)
    let j : Fin m := ⟨q.val - 2, by omega⟩
    have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
    have hq0 : q.val ≠ 0 := by omega
    have hq1' : q.val ≠ 1 := by omega
    rw [hp_eq] at hsum
    simp only [a, genMCycleTuple, ↓reduceIte, hq0, hq1', hqA, ↓reduceDIte] at hsum
    have hZ : ((2 ^ mCycleLen r s * x ⟨0, hm⟩ : ℕ) : ℤ) =
        ((d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℕ) : ℤ) := by
      linarith
    have hN : 2 ^ mCycleLen r s * x ⟨0, hm⟩ =
        d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) := by
      exact_mod_cast hZ
    have hBle := genMCycleB_add_block_le r s j
    have hr1 := hc.hr j
    have hs1 := hc.hs j
    have hLsplit : 2 ^ mCycleLen r s =
        2 ^ (genMCycleB r s j) * 2 ^ (mCycleLen r s - genMCycleB r s j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hrew : 2 ^ (genMCycleB r s j) *
        (2 ^ (mCycleLen r s - genMCycleB r s j) * x ⟨0, hm⟩) =
        2 ^ (genMCycleB r s j) * (d * 3 ^ (genMCycleA r j + r j)) := by
      calc
        2 ^ (genMCycleB r s j) * (2 ^ (mCycleLen r s - genMCycleB r s j) * x ⟨0, hm⟩)
          = 2 ^ mCycleLen r s * x ⟨0, hm⟩ := by rw [← mul_assoc, ← hLsplit]
        _ = d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) := hN
        _ = 2 ^ (genMCycleB r s j) * (d * 3 ^ (genMCycleA r j + r j)) := by ring
    have hcan := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ genMCycleB r s j) hrew
    have hlhs_even : (2 ^ (mCycleLen r s - genMCycleB r s j) * x ⟨0, hm⟩) % 2 = 0 := by
      have hd2 : 2 ∣ 2 ^ (mCycleLen r s - genMCycleB r s j) :=
        dvd_pow_self 2 (by omega)
      have : 2 ∣ 2 ^ (mCycleLen r s - genMCycleB r s j) * x ⟨0, hm⟩ :=
        dvd_mul_of_dvd_left hd2 _
      omega
    have hrhs_odd : (d * 3 ^ (genMCycleA r j + r j)) % 2 = 1 := by
      rw [Nat.mul_mod, hc.hd, three_pow_mod2']
    omega
  · -- Case (2+m+j', 1): 3^K * x0 = d * 3^(A_{j'}) * 2^(B_{j'} + r_{j'})
    let j' : Fin m := ⟨p.val - 2 - m, by omega⟩
    have hq_eq : q = ⟨1, by omega⟩ := Fin.ext hq1
    have hp0' : p.val ≠ 0 := by omega
    have hp1' : p.val ≠ 1 := by omega
    have hp_not : ¬ p.val < 2 + m := by omega
    rw [hq_eq] at hsum
    simp only [a, genMCycleTuple, hp0', hp1', hp_not, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, ↓reduceDIte] at hsum
    have hZ : ((3 ^ mCycleOddSteps r * x ⟨0, hm⟩ : ℕ) : ℤ) =
        ((d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j') : ℕ) : ℤ) := by
      linarith
    have hN : 3 ^ mCycleOddSteps r * x ⟨0, hm⟩ =
        d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j') := by
      exact_mod_cast hZ
    have hr1 := hc.hr j'
    have hlhs_odd : (3 ^ mCycleOddSteps r * x ⟨0, hm⟩) % 2 = 1 := by
      rw [Nat.mul_mod, three_pow_mod2', hx0_odd]
    have hrhs_even : (d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j')) % 2 = 0 := by
      have hd2 : 2 ∣ 2 ^ (genMCycleB r s j' + r j') := dvd_pow_self 2 (by omega)
      have : 2 ∣ d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j') :=
        dvd_mul_of_dvd_right hd2 _
      omega
    omega
  · -- Case (2+m+j', 2+j): d * 3^(A_j + r_j) * 2^(B_j) = d * 3^(A_{j'}) * 2^(B_{j'} + r_{j'})
    let j : Fin m := ⟨q.val - 2, by omega⟩
    let j' : Fin m := ⟨p.val - 2 - m, by omega⟩
    have hp0' : p.val ≠ 0 := by omega
    have hp1' : p.val ≠ 1 := by omega
    have hp_not : ¬ p.val < 2 + m := by omega
    have hq0' : q.val ≠ 0 := by omega
    have hq1' : q.val ≠ 1 := by omega
    simp only [a, genMCycleTuple, hp0', hp1', hp_not, hq0', hq1', hqA,
      ↓reduceIte, ↓reduceDIte] at hsum
    have hZ : ((d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) : ℕ) : ℤ) =
        ((d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j') : ℕ) : ℤ) := by
      linarith
    have hN : d * (3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j)) =
        d * (3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j')) := by
      have hN0 : d * 3 ^ (genMCycleA r j + r j) * 2 ^ (genMCycleB r s j) =
          d * 3 ^ (genMCycleA r j') * 2 ^ (genMCycleB r s j' + r j') := by
        exact_mod_cast hZ
      linarith
    have hcan := Nat.eq_of_mul_eq_mul_left hd_pos hN
    obtain ⟨hAeq, hBeq⟩ := eq_of_pow_three_mul_pow_two hcan
    by_cases hle : j.val ≤ j'.val
    · have hAle := genMCycleA_anti r hle
      have hr1 := hc.hr j
      omega
    · have hlt : j'.val < j.val := by omega
      have hBstep := genMCycleB_step_le r s hlt
      have hs1 := hc.hs j'
      omega

/-- **Unconditional all-`m` exclusion of vanishing 2-term subsums**: for every `m ≥ 1`, every
odd `d ≥ 1`, and every generalized `3x+d` `m`-cycle, no two entries of `genMCycleTuple` sum to
zero. -/
theorem genMCycleTuple_no_two_term_subsum {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (u v : Fin (2 * m + 2)) :
    genMCycleTuple d m hc.hm x r s u + genMCycleTuple d m hc.hm x r s v ≠ 0 := by
  set a := genMCycleTuple d m hc.hm x r s
  have hpos_of : ∀ i : Fin (2 * m + 2), i.val = 0 ∨ 2 + m ≤ i.val → 0 < a i := by
    intro i hi
    have hd_pos : 0 < d := by have := hc.hd; omega
    have hx0_pos : 0 < x ⟨0, hc.hm⟩ := hc.hx ⟨0, hc.hm⟩
    rcases hi with h0 | hB
    · have heq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [heq]
      change (0 : ℤ) < (2 ^ mCycleLen r s * x ⟨0, hc.hm⟩ : ℕ)
      exact_mod_cast Nat.mul_pos (by positivity) hx0_pos
    · have hne0 : i.val ≠ 0 := by omega
      have hne1 : i.val ≠ 1 := by omega
      have hnot : ¬ i.val < 2 + m := by omega
      simp only [a, genMCycleTuple, hne0, hne1, hnot, ↓reduceIte, ↓reduceDIte]
      exact_mod_cast (by positivity :
        0 < d * 3 ^ (genMCycleA r ⟨i.val - 2 - m, by omega⟩) *
          2 ^ (genMCycleB r s ⟨i.val - 2 - m, by omega⟩ +
            r ⟨i.val - 2 - m, by omega⟩))
  have hneg_of : ∀ i : Fin (2 * m + 2),
      i.val = 1 ∨ (2 ≤ i.val ∧ i.val < 2 + m) → a i < 0 := by
    intro i hi
    have hd_pos : 0 < d := by have := hc.hd; omega
    have hx0_pos : 0 < x ⟨0, hc.hm⟩ := hc.hx ⟨0, hc.hm⟩
    rcases hi with h1 | ⟨h2, hA⟩
    · have heq : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [heq]
      change -((3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ : ℕ) : ℤ) < 0
      have : 0 < 3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩ := Nat.mul_pos (by positivity) hx0_pos
      omega
    · have hne0 : i.val ≠ 0 := by omega
      have hne1 : i.val ≠ 1 := by omega
      simp only [a, genMCycleTuple, hne0, hne1, hA, ↓reduceIte, ↓reduceDIte]
      have : 0 < d * 3 ^ (genMCycleA r ⟨i.val - 2, by omega⟩ + r ⟨i.val - 2, by omega⟩) *
          2 ^ (genMCycleB r s ⟨i.val - 2, by omega⟩) := by positivity
      omega
  have hpart : ∀ i : Fin (2 * m + 2),
      (i.val = 0 ∨ 2 + m ≤ i.val) ∨
        (i.val = 1 ∨ (2 ≤ i.val ∧ i.val < 2 + m)) := fun i => by
    omega
  rcases hpart u with huP | huN <;> rcases hpart v with hvP | hvN
  · have h1 := hpos_of u huP; have h2 := hpos_of v hvP; linarith
  · exact no_subsum_pos_neg hc huP hvN
  · rw [add_comm]; exact no_subsum_pos_neg hc hvP huN
  · have h1 := hneg_of u huN; have h2 := hneg_of v hvN; linarith

/-- Both the `x₀`-block `a₀ + a₁` and the complementary `d`-block `∑_{i ≥ 2} aᵢ`
are nonzero. -/
theorem genMCycleTuple_x_block_ne_zero {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) :
    genMCycleTuple d m hc.hm x r s ⟨0, by omega⟩ +
      genMCycleTuple d m hc.hm x r s ⟨1, by omega⟩ ≠ 0 ∧
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 2) => 2 ≤ i.val),
      genMCycleTuple d m hc.hm x r s i ≠ 0 := by
  set a := genMCycleTuple d m hc.hm x r s
  have h01 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0 :=
    genMCycleTuple_no_two_term_subsum hc ⟨0, by omega⟩ ⟨1, by omega⟩
  refine ⟨h01, ?_⟩
  have hsum := genMCycleTuple_sum_eq_zero hc
  have hpart : (Finset.univ : Finset (Fin (2 * m + 2))) =
      insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
        (Finset.univ.filter (fun i : Fin (2 * m + 2) => 2 ≤ i.val))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  have h0_not : (⟨0, by omega⟩ : Fin (2 * m + 2)) ∉
      insert ⟨1, by omega⟩ (Finset.univ.filter (fun i : Fin (2 * m + 2) => 2 ≤ i.val)) := by
    simp
  have h1_not : (⟨1, by omega⟩ : Fin (2 * m + 2)) ∉
      Finset.univ.filter (fun i : Fin (2 * m + 2) => 2 ≤ i.val) := by
    simp
  have hsplit : ∑ i : Fin (2 * m + 2), a i =
      a ⟨0, by omega⟩ + a ⟨1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 2) => 2 ≤ i.val), a i := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, add_assoc]
  intro hrest
  apply h01
  linarith

/-! ### 2b. Exact 2-Adic Valuation Profile & Full-Size Proper-Subsum Exclusion -/

/-- Explicit 2-adic valuation profile of `genMCycleTuple`:
`v₂(a₀) = L`, `v₂(a₁) = 0`, `v₂(a_{2+j}) = B_j`, `v₂(a_{2+m+j}) = B_j + r_j`. -/
@[expose] def genMCycleV2 {m : ℕ} (r s : Fin m → ℕ) (i : Fin (2 * m + 2)) : ℕ :=
  if _h0 : i.val = 0 then
    mCycleLen r s
  else if _h1 : i.val = 1 then
    0
  else if _h2 : i.val < 2 + m then
    genMCycleB r s ⟨i.val - 2, by omega⟩
  else
    genMCycleB r s ⟨i.val - 2 - m, by omega⟩ + r ⟨i.val - 2 - m, by omega⟩

private lemma dvd_and_not_dvd_succ_of_mul_odd {v oddPart : ℕ} {z : ℤ}
    (hodd : oddPart % 2 = 1) (habs : z.natAbs = 2 ^ v * oddPart) :
    ((2 : ℤ) ^ v ∣ z) ∧ ¬ ((2 : ℤ) ^ (v + 1) ∣ z) := by
  have hdvdN : 2 ^ v ∣ z.natAbs := ⟨oddPart, habs⟩
  have hnotN : ¬ (2 ^ (v + 1) ∣ z.natAbs) := by
    rintro ⟨c, hc⟩
    rw [habs, pow_succ] at hc
    have hmul : 2 ^ v * oddPart = 2 ^ v * (2 * c) := by linarith
    have hcan := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ v) hmul
    omega
  constructor
  · exact Int.natCast_dvd.mpr (by simpa [Nat.cast_pow] using hdvdN)
  · intro hd
    have : 2 ^ (v + 1) ∣ z.natAbs := by
      have hcast : (((2 ^ (v + 1) : ℕ) : ℤ)) ∣ z := by simpa [Nat.cast_pow] using hd
      exact Int.natCast_dvd.mp hcast
    exact hnotN this

/-- Exact 2-adic divisibility for every entry of `genMCycleTuple`. -/
theorem genMCycleTuple_v2_exact {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin (2 * m + 2)) :
    let v := genMCycleV2 r s i
    let a := genMCycleTuple d m hc.hm x r s
    ((2 : ℤ) ^ v ∣ a i) ∧ ¬ ((2 : ℤ) ^ (v + 1) ∣ a i) := by
  have hx0_odd : x ⟨0, hc.hm⟩ % 2 = 1 := by
    simpa using hc.odd_steps ⟨0, hc.hm⟩ 0 (hc.hr ⟨0, hc.hm⟩)
  dsimp only
  by_cases h0 : i.val = 0
  · simp only [genMCycleV2, genMCycleTuple, h0, ↓reduceDIte, ↓reduceIte]
    refine dvd_and_not_dvd_succ_of_mul_odd hx0_odd ?_
    exact Int.natAbs_natCast _
  by_cases h1 : i.val = 1
  · simp only [genMCycleV2, genMCycleTuple, h1, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceDIte, ↓reduceIte]
    refine dvd_and_not_dvd_succ_of_mul_odd
      (oddPart := 3 ^ mCycleOddSteps r * x ⟨0, hc.hm⟩) ?_ ?_
    · rw [Nat.mul_mod, three_pow_mod2', hx0_odd]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, pow_zero, one_mul]
  by_cases h2 : i.val < 2 + m
  · simp only [genMCycleV2, genMCycleTuple, h0, h1, h2, ↓reduceDIte, ↓reduceIte]
    set j : Fin m := ⟨i.val - 2, by omega⟩
    refine dvd_and_not_dvd_succ_of_mul_odd
      (oddPart := d * 3 ^ (genMCycleA r j + r j)) ?_ ?_
    · rw [Nat.mul_mod, hc.hd, three_pow_mod2']
    · rw [Int.natAbs_neg, Int.natAbs_natCast, mul_comm]
  · simp only [genMCycleV2, genMCycleTuple, h0, h1, h2, ↓reduceDIte, ↓reduceIte]
    set j : Fin m := ⟨i.val - 2 - m, by omega⟩
    refine dvd_and_not_dvd_succ_of_mul_odd (oddPart := d * 3 ^ (genMCycleA r j)) ?_ ?_
    · rw [Nat.mul_mod, hc.hd, three_pow_mod2']
    · rw [Int.natAbs_natCast, mul_comm]

private lemma genMCycleB_eq_zero_iff {m : ℕ} {r s : Fin m → ℕ}
    (hr : ∀ j, 1 ≤ r j) (j : Fin m) :
    genMCycleB r s j = 0 ↔ j.val = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hlt : (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin m).val < j.val := by
      dsimp; omega
    have hstep := genMCycleB_step_le r s hlt
    have hr0 := hr ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    omega
  · intro hj0
    have hempty : Finset.univ.filter (fun t : Fin m => t.val < j.val) = ∅ := by
      ext t; simp [hj0]
    rw [genMCycleB, hempty, Finset.sum_empty]

/-- Exactly the indices `1` and `2` have 2-adic valuation `0`. -/
theorem genMCycleV2_eq_zero_iff {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (i : Fin (2 * m + 2)) :
    genMCycleV2 r s i = 0 ↔ i.val = 1 ∨ i.val = 2 := by
  have hm := hc.hm
  unfold genMCycleV2
  split_ifs with h0 h1 h2
  · have hBle := genMCycleB_add_block_le r s ⟨0, hm⟩
    have hr0 := hc.hr ⟨0, hm⟩
    have hs0 := hc.hs ⟨0, hm⟩
    omega
  · simp [h1]
  · rw [genMCycleB_eq_zero_iff hc.hr]
    dsimp; omega
  · have hr' := hc.hr ⟨i.val - 2 - m, by omega⟩
    omega

/-- Away from the unique collision pair `{1, 2}`, all entries of `genMCycleV2` are pairwise
distinct. -/
theorem genMCycleV2_eq_imp_one_two {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) {i j : Fin (2 * m + 2)}
    (hij : i ≠ j) (heq : genMCycleV2 r s i = genMCycleV2 r s j) :
    (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) := by
  have hlt_0 : ∀ k : Fin (2 * m + 2), k.val ≠ 0 → genMCycleV2 r s k < mCycleLen r s := by
    intro k hk0
    unfold genMCycleV2
    simp only [hk0, ↓reduceDIte]
    split_ifs with hk1 hk2
    · have hBle := genMCycleB_add_block_le r s ⟨0, hc.hm⟩
      have hr0 := hc.hr ⟨0, hc.hm⟩
      have hs0 := hc.hs ⟨0, hc.hm⟩
      omega
    · set t : Fin m := ⟨k.val - 2, by omega⟩
      have hBle := genMCycleB_add_block_le r s t
      have hrt := hc.hr t
      have hst := hc.hs t
      omega
    · set t : Fin m := ⟨k.val - 2 - m, by omega⟩
      have hBle := genMCycleB_add_block_le r s t
      have hst := hc.hs t
      omega
  have hi0 : i.val ≠ 0 := by
    intro h0
    have hj0 : j.val ≠ 0 := fun hj => hij (Fin.ext (by omega))
    have hlt := hlt_0 j hj0
    rw [show genMCycleV2 r s i = mCycleLen r s by simp [genMCycleV2, h0]] at heq
    omega
  have hj0 : j.val ≠ 0 := by
    intro h0
    have hlt := hlt_0 i hi0
    rw [show genMCycleV2 r s j = mCycleLen r s by simp [genMCycleV2, h0]] at heq
    omega
  by_cases hi1 : i.val = 1
  · have hv0 : genMCycleV2 r s j = 0 := by
      rw [← heq]; simp [genMCycleV2, hi1]
    rcases (genMCycleV2_eq_zero_iff hc j).mp hv0 with hj1 | hj2
    · exact absurd (Fin.ext (by omega)) hij
    · exact Or.inl ⟨hi1, hj2⟩
  by_cases hj1 : j.val = 1
  · have hv0 : genMCycleV2 r s i = 0 := by
      rw [heq]; simp [genMCycleV2, hj1]
    rcases (genMCycleV2_eq_zero_iff hc i).mp hv0 with hi1' | hi2
    · exact absurd hi1' hi1
    · exact Or.inr ⟨hi2, hj1⟩
  exfalso
  have hmid_ne : ∀ (a b : Fin m),
      genMCycleB r s a ≠ genMCycleB r s b + r b := fun a b heqB => by
    by_cases hab : a.val ≤ b.val
    · have hle : genMCycleB r s a ≤ genMCycleB r s b := by
        refine Finset.sum_le_sum_of_subset fun t ht => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have hrb := hc.hr b
      omega
    · have hstep := genMCycleB_step_le r s (by omega : b.val < a.val)
      have hsb := hc.hs b
      omega
  have hB_inj : ∀ (a b : Fin m), genMCycleB r s a = genMCycleB r s b → a = b :=
    fun a b heqB => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hstep := genMCycleB_step_le r s hlt
      have hra := hc.hr a; have hsa := hc.hs a
      omega
    · have hstep := genMCycleB_step_le r s hgt
      have hrb := hc.hr b; have hsb := hc.hs b
      omega
  have hBr_inj : ∀ (a b : Fin m),
      genMCycleB r s a + r a = genMCycleB r s b + r b → a = b := fun a b heqB => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hstep := genMCycleB_step_le r s hlt
      have hsa := hc.hs a; have hrb := hc.hr b
      omega
    · have hstep := genMCycleB_step_le r s hgt
      have hsb := hc.hs b; have hra := hc.hr a
      omega
  by_cases hi2 : i.val < 2 + m <;> by_cases hj2 : j.val < 2 + m
  · simp only [genMCycleV2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceDIte] at heq
    have hfin := hB_inj ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ heq
    have := congrArg Fin.val hfin
    exact hij (Fin.ext (by dsimp at this; omega))
  · simp only [genMCycleV2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceDIte] at heq
    exact hmid_ne ⟨i.val - 2, by omega⟩ ⟨j.val - 2 - m, by omega⟩ heq
  · simp only [genMCycleV2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceDIte] at heq
    exact hmid_ne ⟨j.val - 2, by omega⟩ ⟨i.val - 2 - m, by omega⟩ heq.symm
  · simp only [genMCycleV2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceDIte] at heq
    have hfin := hBr_inj ⟨i.val - 2 - m, by omega⟩ ⟨j.val - 2 - m, by omega⟩ heq
    have := congrArg Fin.val hfin
    exact hij (Fin.ext (by dsimp at this; omega))

/-- On any subset `S` not containing both indices `1` and `2`, `genMCycleV2` is injective. -/
theorem genMCycleV2_injOn_of_not_both_one_two {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (S : Finset (Fin (2 * m + 2)))
    (hnot : ¬ (⟨1, by have := hc.hm; omega⟩ ∈ S ∧
        ⟨2, by have := hc.hm; omega⟩ ∈ S)) :
    Set.InjOn (genMCycleV2 r s) (S : Set (Fin (2 * m + 2))) := by
  have hm := hc.hm
  intro i hi j hj heq
  by_contra hij
  rcases genMCycleV2_eq_imp_one_two hc hij heq with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
  · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 2)) = i := Fin.ext hi1.symm
    have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) = j := Fin.ext hj2.symm
    exact hnot ⟨h1 ▸ hi, h2 ▸ hj⟩
  · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 2)) = j := Fin.ext hj1.symm
    have h2 : (⟨2, by omega⟩ : Fin (2 * m + 2)) = i := Fin.ext hi2.symm
    exact hnot ⟨h1 ▸ hj, h2 ▸ hi⟩

/-- Any non-empty subset on which `genMCycleV2` is injective has strictly nonzero sum. -/
theorem genMCycleTuple_sum_ne_zero_of_injOn_v2 {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (S : Finset (Fin (2 * m + 2))) (hne : S.Nonempty)
    (hinj : Set.InjOn (genMCycleV2 r s) (S : Set (Fin (2 * m + 2)))) :
    ∑ i ∈ S, genMCycleTuple d m hc.hm x r s i ≠ 0 := by
  set a := genMCycleTuple d m hc.hm x r s
  set vstar := (S.image (genMCycleV2 r s)).min' (hne.image _)
  have hmem_img : vstar ∈ S.image (genMCycleV2 r s) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem_img with ⟨istar, histar, hvstar⟩
  intro hsum
  have hdvd_rest : (2 : ℤ) ^ (vstar + 1) ∣ ∑ i ∈ S.erase istar, a i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have hine : i ≠ istar := Finset.ne_of_mem_erase hi
    have hv_ge : vstar ≤ genMCycleV2 r s i :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS)
    have hv_ne : genMCycleV2 r s i ≠ vstar := fun h =>
      hine (hinj hiS histar (by rw [h, hvstar]))
    have hv_succ : vstar + 1 ≤ genMCycleV2 r s i := by omega
    have hpow : (2 : ℤ) ^ (vstar + 1) ∣ (2 : ℤ) ^ genMCycleV2 r s i :=
      pow_dvd_pow 2 hv_succ
    exact hpow.trans (genMCycleTuple_v2_exact hc i).1
  have hsplit := Finset.add_sum_erase S a histar
  have ha_eq : a istar = - ∑ i ∈ S.erase istar, a i := by linarith
  have hdvd_star : (2 : ℤ) ^ (vstar + 1) ∣ a istar := by
    rw [ha_eq]
    exact dvd_neg.mpr hdvd_rest
  rw [← hvstar] at hdvd_star
  exact (genMCycleTuple_v2_exact hc istar).2 hdvd_star

/-- **Unconditional all-`m` exclusion of all vanishing proper subsums** (`1 ≤ |S| ≤ 2m+1`):
for every `m ≥ 1`, every odd `d ≥ 1`, and every generalized `3x+d` `m`-cycle, no non-empty
proper subset of `genMCycleTuple` sums to zero. -/
theorem genMCycleTuple_no_proper_vanishing_subsum {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s)
    (S : Finset (Fin (2 * m + 2))) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∑ i ∈ S, genMCycleTuple d m hc.hm x r s i ≠ 0 := by
  set a := genMCycleTuple d m hc.hm x r s
  have hm := hc.hm
  by_cases hboth : (⟨1, by omega⟩ : Fin (2 * m + 2)) ∈ S ∧
      (⟨2, by omega⟩ : Fin (2 * m + 2)) ∈ S
  · intro hsum
    set Sc := Finset.univ \ S
    have hSc_ne : Sc.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hproper (Finset.Subset.antisymm (Finset.subset_univ S) hempty)
    have hSc_not : ¬ ((⟨1, by omega⟩ : Fin (2 * m + 2)) ∈ Sc ∧
        (⟨2, by omega⟩ : Fin (2 * m + 2)) ∈ Sc) := by
      rintro ⟨h1, _⟩
      exact (Finset.mem_sdiff.mp h1).2 hboth.1
    have hSc_sum : ∑ i ∈ Sc, a i = 0 := by
      have hpart := Finset.sum_sdiff (Finset.subset_univ S) (f := a)
      have htot := genMCycleTuple_sum_eq_zero hc
      linarith
    exact genMCycleTuple_sum_ne_zero_of_injOn_v2 hc Sc hSc_ne
      (genMCycleV2_injOn_of_not_both_one_two hc Sc hSc_not) hSc_sum
  · exact genMCycleTuple_sum_ne_zero_of_injOn_v2 hc S hne
      (genMCycleV2_injOn_of_not_both_one_two hc S hboth)

private lemma genMCycleTuple_one_eq_genOneCircuitTuple (d x n b : ℕ) :
    genMCycleTuple d 1 (by decide) (fun _ => x) (fun _ => n) (fun _ => b) =
      genOneCircuitTuple d x n b := by
  funext i
  fin_cases i
  · simp [genMCycleTuple, genOneCircuitTuple, mCycleLen]
  · simp [genMCycleTuple, genOneCircuitTuple, mCycleOddSteps]
  · have hA : genMCycleA (fun _ : Fin 1 => n) ⟨0, by decide⟩ = 0 := by
      simp [genMCycleA]
    have hB : genMCycleB (fun _ : Fin 1 => n) (fun _ : Fin 1 => b) ⟨0, by decide⟩ = 0 := by
      simp [genMCycleB]
    change -((d * 3 ^ (genMCycleA (fun _ : Fin 1 => n) ⟨0, by decide⟩ + n) *
      2 ^ (genMCycleB (fun _ : Fin 1 => n) (fun _ : Fin 1 => b) ⟨0, by decide⟩) : ℕ) : ℤ) =
      -((d * 3 ^ n : ℕ) : ℤ)
    rw [hA, hB, zero_add, pow_zero, mul_one]
  · have hA : genMCycleA (fun _ : Fin 1 => n) ⟨0, by decide⟩ = 0 := by
      simp [genMCycleA]
    have hB : genMCycleB (fun _ : Fin 1 => n) (fun _ : Fin 1 => b) ⟨0, by decide⟩ = 0 := by
      simp [genMCycleB]
    change ((d * 3 ^ (genMCycleA (fun _ : Fin 1 => n) ⟨0, by decide⟩) *
      2 ^ (genMCycleB (fun _ : Fin 1 => n)
        (fun _ : Fin 1 => b) ⟨0, by decide⟩ + n) : ℕ) : ℤ) =
      ((d * 2 ^ n : ℕ) : ℤ)
    rw [hA, hB, zero_add, pow_zero, mul_one]

/-- **Unconditional 1-circuit corollary**: all 14 non-empty proper subsets of
`genOneCircuitTuple` have strictly nonzero sum (strictly strengthening exclusion of the 3
degree-1 lines `fourTermDiagLocus`). -/
theorem genOneCircuitTuple_no_proper_vanishing_subsum {d x n b : ℕ}
    (hc : IsGenOneCircuit d x n b)
    (S : Finset (Fin 4)) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∑ i ∈ S, genOneCircuitTuple d x n b i ≠ 0 := by
  have h := genMCycleTuple_no_proper_vanishing_subsum (isGenMCycle_of_oneCircuit hc) S hne hproper
  rwa [genMCycleTuple_one_eq_genOneCircuitTuple] at h

/-! ## 3. Sharpened Primitive Height and Conditional Length Bounds (Saving `log d`) -/

/-- Sharpened projective height lower bound for a primitive generalized `3x+d` `m`-cycle
(`Coprime x₀ d`): since `gcd = 1`, the `- log d` loss vanishes. -/
theorem genMCycle_height_lb_primitive {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s) (hcop : Nat.Coprime (x ⟨0, hc.hm⟩) d) :
    (mCycleLen r s : ℝ) * Real.log 2 + Real.log (x ⟨0, hc.hm⟩ : ℝ) ≤
      oaiTupleHeight (fun i => (genMCycleTuple d m hc.hm x r s i : ℚ)) := by
  set a := genMCycleTuple d m hc.hm x r s
  have hht := oaiTupleHeight_int_ge a (genMCycleTuple_ne_zero hc) ⟨0, by omega⟩
  have hgcd1 := genMCycleTuple_gcd_eq_one_of_coprime hc hcop
  have h0_val : (a ⟨0, by omega⟩).natAbs = 2 ^ mCycleLen r s * x ⟨0, hc.hm⟩ := by
    simp only [a, genMCycleTuple, ↓reduceIte]
    exact Int.natAbs_natCast _
  have hx0_pos : 0 < x ⟨0, hc.hm⟩ := hc.hx ⟨0, hc.hm⟩
  dsimp only at hht
  rw [h0_val, hgcd1, Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hht
  exact hht

/-- Baker-free sharpened length bound for primitive generalized `3x+d` `m`-cycles in generic
position under `SharpHigherABCAt (2*m+1) ε P C` (`0 < ε < 1`), saving a full `log d`. -/
theorem gen_mcycle_len_bound_primitive_of_sharp_higher_abc {d m : ℕ} {ε C : ℝ}
    {P : MvPolynomial (Fin (2 * m + 1)) ℚ}
    (hε_lo : 0 < ε) (hε_hi : ε < 1)
    (hsharp : SharpHigherABCAt (2 * m + 1) ε P C)
    {x r s : Fin m → ℕ} (hc : IsGenMCycle d m x r s)
    (hcop : Nat.Coprime (x ⟨0, hc.hm⟩) d)
    (hmin : ∀ i, x ⟨0, hc.hm⟩ ≤ x i)
    (hgeneric : MvPolynomial.aeval
      ((fun i => (genMCycleTuple d m hc.hm x r s i : ℚ)) ∘ Fin.castSucc) P ≠ 0) :
    (mCycleLen r s : ℝ) <
      (ε * Real.log (m * d : ℝ) + (1 + ε) * Real.log (6 * d : ℝ) + C) /
        ((1 - ε) * Real.log 2) := by
  set a : Fin (2 * m + 2) → ℤ := genMCycleTuple d m hc.hm x r s
  set aq : Fin (2 * m + 2) → ℚ := fun i => (a i : ℚ)
  set x0 := x ⟨0, hc.hm⟩
  set L := mCycleLen r s
  have hd_pos : 1 ≤ d := by have := hc.hd; omega
  have hm_pos : 1 ≤ m := hc.hm
  have hx0_pos : 1 ≤ x0 := hc.hx ⟨0, hc.hm⟩
  have hsum : ∑ i, aq i = 0 := by
    change ∑ i, (a i : ℚ) = 0
    exact_mod_cast genMCycleTuple_sum_eq_zero hc
  have hne : ∀ i, aq i ≠ 0 := fun i => by
    change (a i : ℚ) ≠ 0
    exact_mod_cast genMCycleTuple_ne_zero hc i
  have hmain := hsharp aq hsum hne hgeneric
  have hht_lb := genMCycle_height_lb_primitive hc hcop
  have hrad_ub : oaiRadical aq ≤ Real.log (6 * (d : ℝ)) + Real.log (x0 : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_pos
    have h1 := oaiRadical_int_le_log_rad a (genMCycleTuple_ne_zero hc)
      (M := 6 * d * x0) (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
      (fun i p hp hdvd => genMCycleTuple_prime_dvd hc i hp hdvd)
    have h2 : (abcRadical (6 * d * x0) : ℝ) ≤ (6 * d * x0 : ℝ) := by
      exact_mod_cast abcRadical_le_self
        (Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hx0_pos)
    have h3 := Real.log_le_log (by exact_mod_cast abcRadical_pos (n := 6 * d * x0)) h2
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    linarith
  have hx0_ub : Real.log (x0 : ℝ) < Real.log (m * d : ℝ) + (L : ℝ) * Real.log 2 := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hx0R : (0 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_pos
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h := gen_mcycle_min_lt_two_pow hc hx0_pos hmin
    have hlog := Real.log_lt_log hx0R h
    rw [Real.log_mul (by positivity) (pow_ne_zero L (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_pow] at hlog
    exact hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcomb : (L : ℝ) * Real.log 2 + Real.log (x0 : ℝ) ≤
      (1 + ε) * (Real.log (6 * (d : ℝ)) + Real.log (x0 : ℝ)) + C := by
    have := mul_le_mul_of_nonneg_left hrad_ub (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have hεx : ε * Real.log (x0 : ℝ) <
      ε * (Real.log (m * d : ℝ) + (L : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hx0_ub hε_lo
  rw [lt_div_iff₀ (mul_pos (by linarith) hlog2)]
  linarith

/-- Sharpened projective height lower bound for a primitive generalized `3x+d` `1`-circuit
(`Coprime x d`): since `gcd = 1`, the `- log d` loss vanishes. -/
theorem genOneCircuit_height_lb_primitive {d x n b : ℕ} (hc : IsGenOneCircuit d x n b)
    (hcop : Nat.Coprime x d) :
    ((n + b : ℕ) : ℝ) * Real.log 2 + Real.log (x : ℝ) ≤
      oaiTupleHeight (fourTermCoords (genOneCircuitAffine d x n b)) := by
  rw [oaiTupleHeight_genOneCircuitAffine hc]
  have hht := oaiTupleHeight_int_ge (genOneCircuitTuple d x n b)
    (genOneCircuitTuple_ne_zero hc) 0
  have hgcd1 := genOneCircuitTuple_gcd_eq_one_of_coprime hc hcop
  have h0_val : (genOneCircuitTuple d x n b 0).natAbs = 2 ^ (n + b) * x := by
    change ((2 ^ (n + b) * x : ℕ) : ℤ).natAbs = 2 ^ (n + b) * x
    exact Int.natAbs_natCast _
  have hx_pos : 0 < x := hc.hx
  dsimp only at hht
  rw [h0_val, hgcd1, Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hht
  exact hht

/-- Baker-free sharpened length bound for primitive generalized `3x+d` `1`-circuits
(`Coprime x d`) under `FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ`
(`1 < c < 2`), saving a full `log d` with explicit avoidance of `E_hi`. -/
theorem gen_one_circuit_bound_primitive_of_fourTerm_outside_diag_conic12_and_hi {c : ℝ}
    {E_hi : Set (Fin 2 → ℚ)} (hc_lo : 1 < c) (hc_hi : c < 2)
    (hest : FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ) :
    ∃ C : ℝ, ∀ {d x n b : ℕ}, IsGenOneCircuit d x n b → Nat.Coprime x d →
      genOneCircuitAffine d x n b ∉ E_hi →
        ((n + b : ℕ) : ℝ) < ((2 * c - 1) * Real.log (d : ℝ) + c * Real.log 6 + C) /
          ((2 - c) * Real.log 2) := by
  obtain ⟨C, hC⟩ := hest
  refine ⟨C, ?_⟩
  intro d x n b hcyc hcop hnot_hi
  have hd_pos : 1 ≤ d := by have := hcyc.hd; omega
  have hx_pos : 1 ≤ x := hcyc.hx
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmem : genOneCircuitAffine d x n b ∈
      (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ := by
    rintro ((hd | hcon) | hhi)
    · exact genOneCircuit_not_mem_diagLocus hcyc hd
    · exact genOneCircuit_not_mem_conic12Locus hcyc hcon
    · exact hnot_hi hhi
  have hmain := hC (genOneCircuitAffine d x n b)
    (fourTermOpenU_genOneCircuitAffine hcyc) hmem
  have hlb := genOneCircuit_height_lb_primitive hcyc hcop
  have hub := genOneCircuit_radical_ub hcyc
  have hx_lt : Real.log (x : ℝ) < Real.log (d : ℝ) + ((n + b : ℕ) : ℝ) * Real.log 2 := by
    have h := gen_mcycle_min_lt_two_pow (isGenMCycle_of_oneCircuit hcyc) hx_pos (fun _ => le_rfl)
    have hL : mCycleLen (fun _ : Fin 1 => n) (fun _ : Fin 1 => b) = n + b := by
      simp [mCycleLen]
    rw [hL] at h
    have hlog := Real.log_lt_log hxR h
    have h1d : (1 * (d : ℝ)) = (d : ℝ) := one_mul _
    rw [Nat.cast_one, h1d,
      Real.log_mul hdR.ne' (pow_ne_zero (n + b) (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_pow] at hlog
    exact hlog
  have h6d : Real.log (6 * (d : ℝ)) = Real.log 6 + Real.log (d : ℝ) :=
    Real.log_mul (by norm_num) hdR.ne'
  have hcmul : c * oaiRadical (fourTermCoords (genOneCircuitAffine d x n b)) ≤
      c * (Real.log (6 * (d : ℝ)) + Real.log (x : ℝ)) :=
    mul_le_mul_of_nonneg_left hub (by linarith)
  rw [h6d] at hcmul
  have hcx : (c - 1) * Real.log (x : ℝ) <
      (c - 1) * (Real.log (d : ℝ) + ((n + b : ℕ) : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hx_lt (by linarith)
  rw [lt_div_iff₀ (mul_pos (by linarith) hlog2)]
  linarith

end CollatzLab
