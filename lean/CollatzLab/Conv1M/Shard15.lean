/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.Conv1M.Engine

/-!
# Mod-64 Kernel Reflection Shard `r = 15` below `1179648`
-/

public section

namespace CollatzLab

/-- Kernel reflection for depth-6 residue branch `r ≡ 15 (mod 64)` below `1179648`. -/
theorem check_shard15_lt_1179648 : checkPrunedMod16 29 6 18 10 6 15 = true := by rfl

end CollatzLab

end
