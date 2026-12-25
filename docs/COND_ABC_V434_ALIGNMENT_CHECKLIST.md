# `openai/math` Family 383（`v4.34.1`）↔ `CollatzLab/ConditionalABC/`（`v4.36.0`）逐项对齐检查清单

> **目的**：确保在 `openai/math` Family 383 完成传统人类同行评议后，[Plugs/UnconditionalBridge.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Plugs/UnconditionalBridge.lean) 可通过取消注释单行 `import` 零改动实例化全部接口，并记录工具链版本差异（上游 `leanprover/lean4:v4.34.1` vs. 本地预编译缓存 `leanprover/lean4:v4.36.0`）。

---

## 一、`EffectiveABC.lean` 对齐表

参考文件：[docs/references/openai_math_383/EffectiveABC.lean](file:///home/canary/antigravity/docs/references/openai_math_383/EffectiveABC.lean)
本地文件：[CollatzLab/ConditionalABC/Interfaces/Family383.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Interfaces/Family383.lean)

| 上游声明（`OAI.NumberTheory.ABC`） | 上游行号 | 本地声明（`CollatzLab.ConditionalABC.Interfaces`） | 对齐状态 |
| :--- | :---: | :--- | :---: |
| `def radical (n : ℕ) : ℕ := n.primeFactors.prod id` | 12 | `def radical (n : ℕ) : ℕ := n.primeFactors.prod id` | **逐字一致** |
| `noncomputable def Effective.eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)` | 19 | `noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)` | **逐字一致** |
| `noncomputable def Effective.wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊` | 22 | `noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊` | **逐字一致** |
| `noncomputable def Effective.digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)` | 25 | `noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)` | **逐字一致** |
| `noncomputable def Effective.heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)` | 28 | `noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)` | **逐字一致** |
| `noncomputable def Effective.cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)` | 31 | `noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)` | **逐字一致** |
| `Effective.log_radical_bound` | 59–63 | `EffectiveABCInterface.log_radical_bound` | **逐字一致** |
| `Effective.explicit_abc_bound` | 67–69 | `EffectiveABCInterface.explicit_abc_bound` | **逐字一致** |

---

## 二、`SharpHigherABC.lean` 对齐表

参考文件：[docs/references/openai_math_383/SharpHigherABC.lean](file:///home/canary/antigravity/docs/references/openai_math_383/SharpHigherABC.lean)
本地文件：[CollatzLab/ConditionalABC/Interfaces/Family383.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Interfaces/Family383.lean)

| 上游声明（`OAI.NumberTheory.Vojta`） | 上游行号 | 本地声明（`CollatzLab.ConditionalABC.Interfaces`） | 对齐状态 |
| :--- | :---: | :--- | :---: |
| `def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ` | 9–10 | `noncomputable def normalizedLogDiscriminant` | **逐字一致** |
| `def Unbounded.cost (u : ℝ) (F : Type) ... : ℝ` | 17–18 | `noncomputable def cost (u : ℝ) (F : Type) ... : ℝ` | **逐字一致** |
| `def Unbounded.charge (F E : Type) ... : ℝ` | 21–25 | `noncomputable def charge (F E : Type) ... : ℝ` | **逐字一致** |
| `def Unbounded.tupleHeight (a : ι → E) : ℝ` | 33–34 | `noncomputable def tupleHeight (a : ι → E) : ℝ` | **逐字一致** |
| `def Unbounded.radical (a : ι → E) : ℝ` | 39–42 | `noncomputable def vojtaRadical (a : ι → E) : ℝ` | **定义体逐字一致**（仅重命名避开 `Nat` `radical`） |
| `def Unbounded.ratioField (F : Type) ...` | 45–47 | `noncomputable def ratioField (F : Type) ...` | **逐字一致** |
| `theorem Unbounded.sharp_higher_abc` | 50–63 | `SharpHigherABCInterface.sharp_higher_abc` | **逐字一致** |

---

## 三、`MinimalFourTermException.lean` 与 `EffectiveVojta.lean` 说明

1. **`MinimalFourTermException.lean`**（[参考文献](file:///home/canary/antigravity/docs/references/openai_math_383/MinimalFourTermException.lean) 第 361–386 行）：上游返回 `(∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad`。本地 `FourTermExceptionInterface (exceptional : ℝ → Set (Fin 4 → ℚ)) : Prop` 采用纯 `Prop` 抽象包装（避免引入 `ComplexCode`/`PolyCode`/`RatCode` 编码基础设施），且在当前 `OneCycle`/`CombinedBound` 主线中**不依赖**该接口（1-circuit 已直接由 3 项 `EffectiveABC` 零例外证出）。
2. **`EffectiveVojta.lean`**（[参考文献](file:///home/canary/antigravity/docs/references/openai_math_383/EffectiveVojta.lean) 第 1040–1059 行）：`Solvers.{coverage, solve_correct, prescribed_correct}` 提供可计算例外集 `Cut` 与正整数常数 `C : ℤ`。本工程在 `m ≥ 2` 处将其抽象为显式参数 `ParamHigherABCInterface (2*m+1) ε C P`，待后续如需显式可计算常数时直接实例化。

---

## 四、工具链差异与 `Plugs/UnconditionalBridge.lean` 单行激活步骤

### 已知 `v4.34.1` → `v4.36.0` 升级注意事项
- 本地工作区因预编译 Mathlib 缓存固定为 `v4.36.0`（commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）；`openai/math` Family 383 使用 `v4.34.1`。
- 切换为单仓库联编前，须先确认以下 3 项：
  1. 在 `lakefile.toml` 引入同一 `leanprover/lean4` 版本（或将 `ConditionalABC` 迁至独立 `v4.34.1` 仓库，本目录仅依赖标准 `Mathlib` 公共 API，无任何 `v4.36.0` 专有语法，需将 `push Not` / `dite_eq_left` 等弃用名按 `v4.34.1` 回核一遍）；
  2. 核对 `Height.logHeight` 与 `Ideal.ramificationIdx` 在 `v4.34.1` 与 `v4.36.0` 中是否为定义等式（`rfl`）——若上游 `def` 与本地 `def` 同构，则直接通过 `rfl` / `convert` 桥接；
  3. 仅在人类数学界正式确认 `openai/math` Family 383 后，才取消 `Plugs/UnconditionalBridge.lean` 中的注释：

```lean
import OAI.NumberTheory.ABC.Effective
import OAI.NumberTheory.Vojta.Unbounded

def family383EffectiveABC :
    CollatzLab.ConditionalABC.Interfaces.EffectiveABCInterface where
  log_radical_bound := OAI.NumberTheory.ABC.Effective.log_radical_bound
  explicit_abc_bound := OAI.NumberTheory.ABC.Effective.explicit_abc_bound

def family383SharpHigherABC :
    CollatzLab.ConditionalABC.Interfaces.SharpHigherABCInterface where
  sharp_higher_abc := OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
```

启用后，直接调用：
- `upgradeOneCycle family383EffectiveABC`
- `upgradeCombined3x1 family383EffectiveABC`
- `upgradeMCycle family383SharpHigherABC q d m hm hε hε1`
即可在不改动任何证明模块的情况下获得无条件定理；若未来常数 $C$ 被压缩至 $10^{200}/10^{45}/10^{100}$ 以下，则 `upgradeComplete{3x1,5x1,3x5}` 立即可给出全 $\mathbb{N}$ 零缺口完整分类。
