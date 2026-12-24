/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 27` below `1179648` (4 Depth-8 Leaves)
-/

public section

namespace CollatzLab

private lemma h8_27 : checkPrunedMod16 29 6 18 8 8 27 = true := by rfl

private lemma h8_91 : checkPrunedMod16 29 6 18 8 8 91 = true := by rfl

private lemma h8_155 : checkPrunedMod16 29 6 18 8 8 155 = true := by rfl

private lemma h8_219 : checkPrunedMod16 29 6 18 8 8 219 = true := by rfl

/-- Kernel reflection for depth-6 residue branch `r ≡ 27 (mod 64)` below `1179648`. -/
theorem check_shard27_lt_1179648 : checkPrunedMod16 29 6 18 10 6 27 = true :=
  checkPrunedMod16_step
    (checkPrunedMod16_step h8_27 h8_155)
    (checkPrunedMod16_step h8_91 h8_219)

end CollatzLab

end
