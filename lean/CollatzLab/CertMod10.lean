/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Descent
import Mathlib.Tactic.NormNum

/-!
# Mod-1024 Closure Certificates (`M = 10`)

This module verifies purely in the Lean 4 kernel (`by decide`) the exact
mod-`2 ^ 10` odd-residue descent counts for 6-step and 8-step Syracuse descent
(448 of 512 odd residues, i.e. 7/8 of odd integers and 7/16 of all `ℕ`),
together with universal descent theorems for all certified residues mod 1024.
-/

public section

namespace CollatzLab

/-- 6-step descent for all odd residues mod `1024` certified by `certifiesDescent 6 10`. -/
theorem hasDescent6_of_certified_mod1024 (n : ℕ) (hn : 1 < n)
    (h : certifiesDescent 6 10 (n % 1024) = true) : HasDescent 6 n :=
  hasDescent_of_certifiesDescent h (by norm_num) hn

/-- 8-step descent for all odd residues mod `1024` certified by `certifiesDescent 8 10`. -/
theorem hasDescent8_of_certified_mod1024 (n : ℕ) (hn : 1 < n)
    (h : certifiesDescent 8 10 (n % 1024) = true) : HasDescent 8 n :=
  hasDescent_of_certifiesDescent h (by norm_num) hn

/-- Exactly 448 of 512 odd residues mod `1024` descend within 6 steps (density 7/8). -/
theorem certifiedOddCount_mod10_step6 : certifiedOddCount 6 10 = 448 := by decide

/-- Exactly 448 of 512 odd residues mod `1024` descend within 8 steps (density 7/8). -/
theorem certifiedOddCount_mod10_step8 : certifiedOddCount 8 10 = 448 := by decide

end CollatzLab

end
