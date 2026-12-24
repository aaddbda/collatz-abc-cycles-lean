/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 63` below `1179648` (Balanced `d = 9 / 10` Leaves)
-/

public section

namespace CollatzLab

private lemma h9_63 : checkPrunedMod16 29 6 18 7 9 63 = true := by rfl

private lemma h10_127 : checkPrunedMod16 29 6 18 6 10 127 = true := by rfl

private lemma h10_639 : checkPrunedMod16 29 6 18 6 10 639 = true := by rfl

private lemma h9_191 : checkPrunedMod16 29 6 18 7 9 191 = true := by rfl

private lemma h10_255 : checkPrunedMod16 29 6 18 6 10 255 = true := by rfl

private lemma h10_767 : checkPrunedMod16 29 6 18 6 10 767 = true := by rfl

private lemma h9_319 : checkPrunedMod16 29 6 18 7 9 319 = true := by rfl

private lemma h9_383 : checkPrunedMod16 29 6 18 7 9 383 = true := by rfl

private lemma h10_447 : checkPrunedMod16 29 6 18 6 10 447 = true := by rfl

private lemma h10_959 : checkPrunedMod16 29 6 18 6 10 959 = true := by rfl

private lemma h10_511 : checkPrunedMod16 29 6 18 6 10 511 = true := by rfl

private lemma h10_1023 : checkPrunedMod16 29 6 18 6 10 1023 = true := by rfl

/-- Kernel reflection for depth-6 residue branch `r ≡ 63 (mod 64)` below `1179648`. -/
theorem check_shard63_lt_1179648 : checkPrunedMod16 29 6 18 10 6 63 = true :=
  checkPrunedMod16_step
    (checkPrunedMod16_step
      (checkPrunedMod16_step h9_63 h9_319)
      (checkPrunedMod16_step h9_191 (checkPrunedMod16_step h10_447 h10_959)))
    (checkPrunedMod16_step
      (checkPrunedMod16_step (checkPrunedMod16_step h10_127 h10_639) h9_383)
      (checkPrunedMod16_step (checkPrunedMod16_step h10_255 h10_767)
        (checkPrunedMod16_step h10_511 h10_1023)))

end CollatzLab

end
