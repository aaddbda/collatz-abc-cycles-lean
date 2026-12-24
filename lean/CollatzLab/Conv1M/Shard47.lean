/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 47` below `1179648` (4 Depth-8 Leaves)
-/

public section

namespace CollatzLab

private lemma h8_47 : checkPrunedMod16 29 6 18 8 8 47 = true := by rfl

private lemma h8_111 : checkPrunedMod16 29 6 18 8 8 111 = true := by rfl

private lemma h8_175 : checkPrunedMod16 29 6 18 8 8 175 = true := by rfl

private lemma h8_239 : checkPrunedMod16 29 6 18 8 8 239 = true := by rfl

/-- Kernel reflection for depth-6 residue branch `r ≡ 47 (mod 64)` below `1179648`. -/
theorem check_shard47_lt_1179648 : checkPrunedMod16 29 6 18 10 6 47 = true :=
  checkPrunedMod16_step
    (checkPrunedMod16_step h8_47 h8_175)
    (checkPrunedMod16_step h8_111 h8_239)

end CollatzLab

end
