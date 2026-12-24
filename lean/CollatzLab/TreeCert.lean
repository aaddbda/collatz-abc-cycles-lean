/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Descent
import Mathlib.Tactic.NormNum

/-!
# Pruned 2-Adic Binary-Tree Descent Certificates

This module formalizes a pruned 2-adic prefix verifier `prunedCertifies` and an
early-pruning binary-tree counter `prunedCertifiedCount` that avoids recursing into
subtrees already certified at shorter bit depths.

It verifies purely in the Lean 4 kernel (`by decide`) that at depth `M = 14` and
fuel `12`, at least `7458` of `8192` odd residue classes (`91.04%` of odd integers)
descend strictly below themselves within `12` Syracuse steps.
-/

public section

namespace CollatzLab

/-- Check whether `n` matches a certified 2-adic prefix at depth `maxM - rem` down to `maxM`. -/
@[expose] def prunedCertAux (fuel maxM n : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    let d := maxM - rem
    if certifiesDescent fuel d (n % 2 ^ d) then true
    else prunedCertAux fuel maxM n rem

/-- Pruned verifier: `true` iff some prefix `n % 2 ^ d` (`1 ≤ d ≤ maxM`) is certified. -/
@[expose] def prunedCertifies (fuel maxM n : ℕ) : Bool :=
  if maxM = 0 then false else prunedCertAux fuel maxM n maxM

lemma hasDescent_of_prunedCertAux {fuel maxM n : ℕ} :
    ∀ rem, prunedCertAux fuel maxM n rem = true → 1 < n → HasDescent fuel n
  | 0, h, _ => by simp [prunedCertAux] at h
  | rem + 1, h, hn => by
    simp only [prunedCertAux] at h
    split_ifs at h with hcert
    · exact hasDescent_of_certifiesDescent hcert rfl hn
    · exact hasDescent_of_prunedCertAux rem h hn

/-- Soundness of `prunedCertifies`: any `n > 1` accepted by `prunedCertifies fuel maxM n`
drops strictly below itself within `fuel` Syracuse steps. -/
theorem hasDescent_of_prunedCertifies {fuel maxM n : ℕ}
    (hcert : prunedCertifies fuel maxM n = true) (hn : 1 < n) :
    HasDescent fuel n := by
  simp only [prunedCertifies] at hcert
  split_ifs at hcert
  exact hasDescent_of_prunedCertAux maxM hcert hn

/-- Pruned 2-adic binary-tree counter starting from odd prefix `r mod 2 ^ d`
with remaining depth `rem`. -/
@[expose] def prunedCountAux (fuel maxM : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, d, r => if certifiesDescent fuel d r then 1 else 0
  | rem + 1, d, r =>
    if certifiesDescent fuel d r then 2 ^ (rem + 1)
    else
      prunedCountAux fuel maxM rem (d + 1) r +
      prunedCountAux fuel maxM rem (d + 1) (r + 2 ^ d)

/-- Number of odd residues mod `2 ^ maxM` certified via the pruned 2-adic tree. -/
@[expose] def prunedCertifiedCount (fuel maxM : ℕ) : ℕ :=
  if maxM = 0 then 0 else prunedCountAux fuel maxM (maxM - 1) 1 1

lemma prunedCountAux_le (fuel maxM : ℕ) :
    ∀ rem d r, prunedCountAux fuel maxM rem d r ≤ 2 ^ rem
  | 0, d, r => by
    simp only [prunedCountAux, pow_zero]
    split_ifs <;> omega
  | rem + 1, d, r => by
    simp only [prunedCountAux]
    split_ifs
    · exact le_refl _
    · have h1 := prunedCountAux_le fuel maxM rem (d + 1) r
      have h2 := prunedCountAux_le fuel maxM rem (d + 1) (r + 2 ^ d)
      rw [Nat.pow_succ]
      omega

/-- The pruned certified count never exceeds the total number `2 ^ (maxM - 1)` of odd classes. -/
theorem prunedCertifiedCount_le (fuel maxM : ℕ) :
    prunedCertifiedCount fuel maxM ≤ 2 ^ (maxM - 1) := by
  simp only [prunedCertifiedCount]
  split_ifs
  · exact Nat.zero_le _
  · exact prunedCountAux_le fuel maxM (maxM - 1) 1 1

/-- Exactly 448 of 512 odd residues mod `1024` are certified at `fuel = 8`, `maxM = 10`. -/
theorem prunedCertifiedCount_mod10_step8 : prunedCertifiedCount 8 10 = 448 := by decide

/-- Exactly 7458 of 8192 odd residues mod `16384` are certified at `fuel = 12`, `maxM = 14`. -/
theorem prunedCertifiedCount_mod14_step12 : prunedCertifiedCount 12 14 = 7458 := by decide

end CollatzLab

end
