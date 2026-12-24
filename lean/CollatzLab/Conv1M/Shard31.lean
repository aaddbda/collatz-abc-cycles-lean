/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 31` below `1179648` (4 Depth-8 Leaves)
-/

public section

namespace CollatzLab

private lemma h8_31 : checkPrunedMod16 29 6 18 8 8 31 = true := by rfl

private lemma h8_95 : checkPrunedMod16 29 6 18 8 8 95 = true := by rfl

private lemma h8_159 : checkPrunedMod16 29 6 18 8 8 159 = true := by rfl

private lemma h8_223 : checkPrunedMod16 29 6 18 8 8 223 = true := by rfl

/-- Kernel reflection for depth-6 residue branch `r ≡ 31 (mod 64)` below `1179648`. -/
theorem check_shard31_lt_1179648 : checkPrunedMod16 29 6 18 10 6 31 = true :=
  checkPrunedMod16_step
    (checkPrunedMod16_step h8_31 h8_159)
    (checkPrunedMod16_step h8_95 h8_223)

end CollatzLab

end
