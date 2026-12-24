/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 39` below `1179648` (4 Depth-8 Leaves)
-/

public section

namespace CollatzLab

private lemma h8_39 : checkPrunedMod16 29 6 18 8 8 39 = true := by rfl

private lemma h8_103 : checkPrunedMod16 29 6 18 8 8 103 = true := by rfl

private lemma h8_167 : checkPrunedMod16 29 6 18 8 8 167 = true := by rfl

private lemma h8_231 : checkPrunedMod16 29 6 18 8 8 231 = true := by rfl

/-- Kernel reflection for depth-6 residue branch `r ≡ 39 (mod 64)` below `1179648`. -/
theorem check_shard39_lt_1179648 : checkPrunedMod16 29 6 18 10 6 39 = true :=
  checkPrunedMod16_step
    (checkPrunedMod16_step h8_39 h8_167)
    (checkPrunedMod16_step h8_103 h8_231)

end CollatzLab

end
