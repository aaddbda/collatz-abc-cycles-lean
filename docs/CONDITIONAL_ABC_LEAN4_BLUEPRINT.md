# Lean 4 条件定理（Conditional ABC）工程蓝图：单行 `import` 可插拔架构

> **文档定位**：本文是 [ROUTE_A_EFFECTIVE_ABC_COLLATZ_HANDOFF.md](file:///home/canary/antigravity/ROUTE_A_EFFECTIVE_ABC_COLLATZ_HANDOFF.md) 的**工程落地与形式化架构伴侣文档**，专门落实“在 Lean 4 里把 `EffectiveHigherABC` 对齐 `openai/math` Family 383 写为显式接口前提，严格证明其在 Collatz $m$-cycles、广义 $3x+d$ / $qx+1$ 周期环与 Syracuse 特定族上的条件显式界，并拼接低界计算排空证书”的完整方案。
> **撰写时间**：2026-12-24
> **对齐目标**：[`openai/math`](https://github.com/openai/math) Family 383（工具链 `leanprover/lean4:v4.34.1`）

---

## 一、核心设计思想：“两头通吃”与单行 `import` 切换架构

> **学术诚实声明**：截至 2026 年 12 月 24 日，`openai/math` Family 383 的 1,189 个 Lean 4 模块已通过独立机器编译（零 `sorry`），但**尚未完成人类数学界的传统同行评议**。因此本工程**严禁**声明“$abc$ 猜想已被无条件确认”，也**严禁**使用自定义 `axiom`。

### 为什么必须用 `structure` 接口而不是 `axiom`？
1. 若使用 `axiom effective_higher_abc`，则 `#print axioms` 会污染整个仓库，违反零自定义公理的验收红线，且审稿人难以一眼区分“哪些是条件前提、哪些是自证结论”。
2. 若使用 **Lean 4 `structure` 打包接口假设**（作为定理的显式参数 `(h : Family383Interface)` 传入）：
   - 仓库内所有定理均保持 **`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`**、零 `sorry`、零 `native_decide`；
   - **情况 1（人类最终确认 OpenAI Family 383）**：新建/启用单个文件 `Plugs/UnconditionalBridge.lean`，用一行 `import` 把已验证的 `openai/math` 定理实例化为 `def family383Proof : Family383Interface := ...`，全部条件定理**零改动自动升级为无条件定理**；
   - **情况 2（OpenAI 证明发现局部漏洞）**：所有 `ConditionalCollatzABC.Theorems.*` 仍然是 100% 严谨、独立可发的 **“Effective Higher $abc \implies$ 显式周期/最小元上界”条件归约论文**，研究投入完全不沉没。

### 推荐仓库/目录结构与依赖流向

```text
ConditionalCollatzABC/
├── lean-toolchain                  # leanprover/lean4:v4.34.1 (对齐 openai/math)
├── lakefile.toml
├── Interfaces/
│   └── Family383.lean              # 逐字对齐 openai/math Family 383 的 structure 接口
├── Core/
│   ├── CycleEquation.lean          # 标准 3x+1、3x+d、qx+d、Syracuse 的精确 (2m+2)-项零和方程
│   ├── RadicalBound.lean           # 证明 rad(全部项) | q·2·rad(d·x₀)
│   └── BakerInterface.lean         # 两对数线性型接口（显式假设或已证初等下界）
├── Certs/
│   └── LowRangeElim.lean           # 低界计算排空有限证书（GPU/C++ 搜出 → Lean 内核验证）
├── Theorems/
│   ├── OneCycle.lean               # 4 项 Steiner / 1-cycle 条件显式界（首个 MVP 里程碑）
│   ├── MCycle.lean                 # 固定 m 波谷环条件显式界（含子零和分解与例外超曲面分流）
│   ├── GenQxPlusD.lean             # 广义 3x+d / qx+1（如 3x+5, 5x+1）条件显式界
│   └── CombinedBound.lean          # 拼接 LowRangeElim + MCycle 的完整双层定理
└── Plugs/
    └── UnconditionalBridge.lean    # [可选开关] 仅在未来人工确认 Family 383 后取消注释单行 import
```

```mermaid
flowchart LR
    I["Interfaces/Family383.lean<br/>(structure 接口, 零 axiom)"] --> T1["Theorems/OneCycle.lean<br/>(4 项方程 MVP)"]
    I --> T2["Theorems/MCycle.lean<br/>(2m+2 项固定 m-cycle)"]
    C["Core/CycleEquation.lean<br/>& RadicalBound.lean"] --> T1
    C --> T2
    B["Core/BakerInterface.lean<br/>(x₀ ≤ exp(O((ln L)²)))"] --> T2
    T2 --> T3["Theorems/GenQxPlusD.lean<br/>(3x+d, qx+1, Syracuse)"]
    L["Certs/LowRangeElim.lean<br/>(GPU/C++ 排空 + Lean 证书)"] --> CB["Theorems/CombinedBound.lean"]
    T3 --> CB
    P["Plugs/UnconditionalBridge.lean<br/>(单行 import 升级无条件)"] -.未来可选注入.-> CB
```

---

## 二、逐字对齐 `openai/math` Family 383 的 Lean 4 接口模板

以下签名已直接对照 `github.com/openai/math`（工具链 `leanprover/lean4:v4.34.1`）核实。

> **重要工程提示**：在自己的仓库中复刻接口时，建议先与 `openai/math/lean/ComparatorChallenges/` 保持**完全同构的 Mathlib 定义**（`Nat.primeFactors`、`Height.logHeight`、`MvPolynomial`、`NumberField`、`HeightOneSpectrum`），这样将来 `Plugs/UnconditionalBridge.lean` 才能零转换直接传入。

### 2.1 `Interfaces/Family383.lean`（精简可编译骨架）

```lean
import Mathlib

namespace ConditionalCollatzABC.Interfaces

/-- 与 OAI.NumberTheory.ABC.radical 完全同构 -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- 与 OAI.NumberTheory.ABC.Effective 的四层指数塔完全同构 -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-- 接口 1：三项有效 abc（对齐 EffectiveABC.lean 第 59–69 行） -/
structure EffectiveABCInterface : Prop where
  log_radical_bound :
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (heightThreshold η : ℝ) ≤ Real.log c →
      (1 - η) * Real.log c < Real.log (radical (a * b * c))
  explicit_abc_bound :
    ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

/-- 参数化小常数版本（便于与 GPU/C++ 低界排空结合做紧致性对照） -/
structure ParamABCInterface (δ C : ℝ) : Prop where
  delta_pos : 0 < δ
  C_pos : 0 < C
  bound : ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)

/-- EffectiveABC 自动蕴含 ParamABC (δ, cutoff δ) -/
theorem EffectiveABCInterface.toParam (h : EffectiveABCInterface) {δ : ℝ} (hδ : 0 < δ) :
    ParamABCInterface δ (cutoff δ : ℝ) where
  delta_pos := hδ
  C_pos := by
    unfold cutoff
    positivity
  bound := h.explicit_abc_bound δ hδ
```

### 2.2 高维多项 `abc` 与 4 项最小例外接口对齐要点
在 `Interfaces/Family383.lean` 中，另外三个接口须严格对齐上游真实字段：

| 上游文件 | 核心定理 / 声明 | 关键注意（防接口失配） |
|---|---|---|
| `SharpHigherABC.lean`（50–63 行） | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` | 含 `∃ P : MvPolynomial (Fin n) ℚ` 例外齐次超曲面；`n = 2 → P = 1`；**注意 `∃ C : ℝ` 是存在性陈述**，没有直接给出闭式函数 `C(n, ε)` |
| `MinimalFourTermException.lean`（尾段 384–385 行） | `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception` | 返回 `∀ c > 1, Four.Smallest c ∧ CanCompute toQbar bad`；直接给出 4 项方程的有限条例外曲线 `bad c` 及其 $\mathbb{Q}$-定义乘积方程 `equation c` |
| `EffectiveVojta.lean`（1040–1058 行） | `Solvers.coverage`、`Solvers.solve_correct`、`Solvers.prescribed_correct` | 提供**可计算（`Partrec`）**的真闭例外集 `Cut` 和正整数常数 `C : ℤ`；若 $m \ge 2$ 需要可计算常数，应从这里取接口而不是仅靠 `sharp_higher_abc` |

### 2.3 `Plugs/UnconditionalBridge.lean` 单行切换示例

```lean
-- 未来当 openai/math Family 383 完成人类同行评议后，只需取消下面注释并添加 lake 依赖：
-- import OAI.NumberTheory.ABC.Effective   -- (单行 import 接入)
--
-- def family383EffectiveABC : ConditionalCollatzABC.Interfaces.EffectiveABCInterface where
--   log_radical_bound := OAI.NumberTheory.ABC.Effective.log_radical_bound
--   explicit_abc_bound := OAI.NumberTheory.ABC.Effective.explicit_abc_bound
--
-- theorem my_m_cycle_bound_unconditional :=
--   ConditionalCollatzABC.Theorems.m_cycle_explicit_bound family383EffectiveABC
```

---

## 三、四大目标族的精确方程与防假命题回归锚点

为避免写错前提证出假命题，下表列出了四类目标族的**精确零和方程**、**根基上界**以及用 Python 现场验证过的**已知真实非平凡环（回归测试锚点）**：

| 目标族 | 精确 $(2m+2)$-项 $S$-单位零和方程（$m$ 个波谷，总奇步 $n=\sum k_j$，总除 2 次数 $L$） | 全部项的根基上界 | 已知真实环（回归测试，**严禁被错误定理排除！**） |
|---|---|---|---|
| **族 1：标准 Collatz $3x+1$** | $2^L x_0 - 3^n x_0 - \sum_{j=1}^m 3^{A_j+k_j} 2^{B_j} + \sum_{j=1}^m 3^{A_j} 2^{B_j+k_j} = 0$ | $\operatorname{rad} \mid 6 \cdot \operatorname{rad}(x_0)$ | 平凡环 `[1]`（$m=1, k_1=1, L=2, x_0=1$） |
| **族 2：广义 $3x+d$**（$d$ 奇，$3 \nmid d$） | $2^L x_0 - 3^n x_0 - \sum_{j=1}^m d \cdot 3^{A_j+k_j} 2^{B_j} + \sum_{j=1}^m d \cdot 3^{A_j} 2^{B_j+k_j} = 0$ | $\operatorname{rad} \mid 6 \cdot \operatorname{rad}(d x_0)$ | $3x+5$：`[1]`、`[5]`、`[19, 31, 49]`、`[23, 37, 29]`、`[187, ..., 1993]`（17 奇步） |
| **族 3：广义 $qx+1$ / $qx+d$**（如 $q=5$） | $2^L x_0 - q^n x_0 - \sum_{j=1}^m d \cdot q^{A_j+k_j} 2^{B_j} + \sum_{j=1}^m d \cdot q^{A_j} 2^{B_j+k_j} = 0$（注意 $q-1$ 替换 $3-1=2$ 归一化） | $\operatorname{rad} \mid 2q \cdot \operatorname{rad}(d x_0)$ | $5x+1$：`[1, 3]`（2 奇步）、`[13, 33, 83]`（3 奇步）、`[17, 43, 27]`（3 奇步） |
| **族 4：Syracuse 特定族**（有界下降 / 固定波谷型） | 将固定模板的 $m$ 段等比上升块与偶步模式直接展开为固定项数 $M$ 的 $\{2,3\}$-单位线性式（如准周期 2-波谷、双阶梯块） | $\operatorname{rad} \mid 6 \cdot \operatorname{rad}(x_0)$ | 先对模板在 $\ge 10^8$ 范围搜索确认无已知小环 |

> **关键数学洞察（为什么必须保留 `m` 固定）**：
> - 对**族 1–3**，设 $S$ 为素因子集合，当波谷数 $m$ 固定时：
>   - 方程项数 $2m+2$ 固定；
>   - 一般位置（$P(a) \ne 0$）下，`sharp_higher_abc` 给出 $\operatorname{tupleHeight}(a) \le (1+\varepsilon)\operatorname{radical}(a) + C$；
>   - 结合 Baker 两对数线性型 $x_0 \le \exp(O((\ln L)^2))$，左端 $\ge L \log 2 - \log x_0$ 对 $L$ **线性增长**，右端 $\le (1+\varepsilon)\log(2q d x_0) + C$ 对 $\ln L$ **仅二次增长**，立刻解出显式上界 $L \le L_{\max}(q, d, m, C, \varepsilon)$ 与 $x_0 \le X_{\max}(q, d, m, C, \varepsilon)$！
> - 对**$m$ 不固定的一般环**（$m = \Theta(n)$）以及**发散轨道 / 自然密度**，项数随 $n$ 无界增长，本蓝图**不适用**。

---

## 四、双层拼接：高界条件定理 + 低界计算排空（GPU/C++ → Lean 4）

必须明确区分**两种不同尺度**的计算排空，切忌混淆：

1. **天文级常数层（对齐 `EffectiveABC.cutoff δ`）**：
   - `cutoff δ` 是四层指数塔，人类及未来可预见算力都**不可能**穷举到 `cutoff δ`。
   - 因此在该层只做**符号化显式不等式**（例如证明“所有 $L > L_{\max}(q, d, m, \text{cutoff}(\delta), \delta)$ 的环不存在”），把上界写成封闭表达式并留给 `EffectiveABC` 常数未来的理论压缩。
2. **可计算排空层（针对 `ParamABCInterface δ C` 或已有 Baker+LLL 常数）**：
   - 用本机 **AMD RX 7900 XT GPU（ROCm HIP）+ 24 核 CPU（C++17 多线程）** 在参数化小常数区间或具体低界 $[1, X_0]$（例如 $m=1, 2$、$L \le 10^4$、$d \le 1000$、以及 $x_0 \le 10^{10}$）上做完整排空；
   - 将排空结果导出为紧凑整数/同余筛证书，在 `Certs/LowRangeElim.lean` 中用 `decide` / 区间反射（**禁用 `native_decide`**）完成内核级零 `sorry` 验收，并在 `Theorems/CombinedBound.lean` 中与高界条件定理无缝拼接：
     $$\text{任意满足条件的环 } \implies \bigl(L \le L_0 \text{ 已由 } \texttt{LowRangeElim}\text{ 排除}\bigr) \lor \bigl(L > L_0 \text{ 已由 } \texttt{MCycle}\text{ 排除}\bigr).$$

---

## 五、两周实施清单与验收标准

### Week 1（MVP 闭环，确保先出 1 份可发表成果）
1. **Day 1（环境 + 回归排雷）**：
   - 新建独立 Lean 4 工程目录（工具链 `leanprover/lean4:v4.34.1`，不改动 `/home/canary/Documents/Codex/`）；
   - 在 `scripts/` 编写 C++17 多线程脚本，对 `3x+1`, `3x+5`, `5x+1` 做 $\ge 10^8$ 样本排雷，确认准确命中第 3 节全部已知环。
2. **Day 2–3（接口与恒等式）**：
   - 落地 `Interfaces/Family383.lean`、`Core/CycleEquation.lean`、`Core/RadicalBound.lean`；
   - 逐项核对 `MinimalFourTermException.lean` 中 `Four.Smallest c` 的精确定义，确保与 `Interfaces/Family383.lean` 零字段偏差。
3. **Day 4–5（首个主力定理 `OneCycle.lean`）**：
   - 证明 4 项方程（$3x+d$ 与 $qx+1$ 的 1-cycle / 广义 Steiner 电路）在 `(SharpHigherABC + MinimalFourTermException)` 条件下的显式周期/最小元上界；
   - 同时对照“强行套 3 项 `EffectiveABC` 平凡失效”的负结果引理（提升论文学术完整度）。
4. **Day 6–7（低界证书 + 验收）**：
   - 落地 `Certs/LowRangeElim.lean` 并用 `lake build`（零报错、零警告、零 `sorry`）和 `#print axioms`（仅 `[propext, Classical.choice, Quot.sound]`）验收。

### Week 2（扩展到固定 $m$-cycle + 撰写 arXiv 短文）
1. 推进 `Theorems/MCycle.lean`（先攻 $m=2, 3$，处理退化子零和归约至 $m' < m$）和 `Theorems/GenQxPlusD.lean`（如 $5x+1$）。
2. 如 `SharpHigherABC` 的 `∃ C` 在 $m \ge 2$ 处难以直接显式化，则诚实分为两个定理：
   - 对 `ParamABCInterface` / `EffectiveVojta` 给定常数 $C$ 的**显式界定理**；
   - 对 `SharpHigherABC` 的**固定 $m$ 有限性 + 可计算例外集定理**。
3. 整理独立短文草稿，推荐投稿 **`math.NT` + `cs.LO`**。

---

## 六、可直接套用的 arXiv 短文结构模板

- **拟定标题**：*Conditional Explicit Bounds for $m$-Cycles of $3x+d$ and $qx+1$ Maps under Effective Higher $abc$, Verified in Lean 4*
- **摘要关键句（稳健防争议）**：
  > We establish a modular Lean 4 framework that formalizes conditional explicit upper bounds on the length and minimum element of fixed-$m$-trough cycles for the Collatz map and generalized $3x+d$ / $qx+1$ maps, parameterized explicitly over the effective and higher-dimensional $abc$ interfaces published in `openai/math` (Family 383). Our proofs do not rely on custom axioms or `sorry`, and remain valid independently of the ongoing human peer review of Family 383; once those upstream theorems are certified, instantiating a single bridge module upgrades all bounds to unconditional theorems.
- **章节骨架**：
  1. Introduction & Relationship to Family 383 (明确区分机器验证与人类同行评议现状)
  2. Why Classical 3-Term $abc$ Fails for General Cycles (给出负结果对照)
  3. The $(2m+2)$-Term $S$-Unit Cycle Formulation & Radical Bound (`Core/`)
  4. Conditional Bounds for 4-Term Circuits & Fixed $m$-Cycles (含 `MinimalFourTermException` 例外曲线处理)
  5. Extensions to $3x+d$, $qx+1$, and Bounded-Descent Syracuse Families
  6. Computational Low-Range Elimination & Lean 4 Verification Architecture (`lake build` + `#print axioms` + 回归测试表)
