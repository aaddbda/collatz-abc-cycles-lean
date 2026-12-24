# 路线 A 交接文档：借助 OpenAI Family 383 有效/高维 $abc$ 推进考拉兹 $m$-cycle 与广义 $3x+d$ 条件显式界

> **文档目的**：供后续研究 Agent 直接接手执行。本路线旨在利用 2026 年 12 月开源的 `openai/math` Family 383 精确 Lean 4 命题接口，为考拉兹固定波谷数 $m$-cycle 及广义 $3x+d$ 周期环建立**零 `sorry`、可复验、接口对齐的显式条件定理（Conditional Theorem）**。
> **撰写时间**：2026-12-24
> **上游仓库**：[`openai/math`](https://github.com/openai/math)（Family 383，提交日期 2026 年 12 月 12 日）

---

## 一、学术定位与边界声明（务必严格遵守）

1. **当前外部状态（2026-12-24）**：
   - `openai/math` Family 383（`preprints/The-abc-conjecture-December-11-2026/paper.pdf` 等）附带的 1,189 个 Lean 4 模块（248,201 行）已通过 MIT 计算数论学家 Andrew Sutherland 在隔离沙盒中的独立编译，**零 `sorry`**。
   - **但传统人类同行评议尚未完成**（尤其需要核查 82 页自然语言论文与 Lean 最终陈述的定义等价性，以及理解其“类多项式坐标 / 张量重因子度量”的新方法）。
2. **本路线采用的稳健策略：显式条件定理**：
   - **绝不**声称“$abc$ 猜想已被人类学术界最终确认”或“已无条件解决考拉兹”。
   - 在 Lean 4 中把 `openai/math` Family 383 的公开陈述（`EffectiveABC`、`SharpHigherABC`、`MinimalFourTermException`、`EffectiveVojta`）写成显式参数假设（`h_abc : ...`），**严禁写入自定义 `axiom`**（遵守本仓库 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]` 规则）。
   - **双向收益**：
     - 若人类数学界最终确认 Family 383，只需替换一行参数传入即可自动升级为**无条件新定理**；
     - 若未来 Family 383 被发现局部问题，我们的“条件归约定理（Effective Higher $abc \implies$ Collatz $m$-cycle 显式界）”本身依然是 100% 严谨、可发 arXiv 的独立数论成果。

---

## 二、已核查的 `openai/math` Family 383 精确接口

关键文件路径（位于 `https://github.com/openai/math`）：
- 总览说明：`lean/docs/383.md`
- `lean/ComparatorChallenges/EffectiveABC.lean`
- `lean/ComparatorChallenges/SharpHigherABC.lean`
- `lean/ComparatorChallenges/MinimalFourTermException.lean`（第 384–385 行附近）
- `lean/ComparatorChallenges/EffectiveVojta.lean`（第 1040–1058 行附近）

### 2.1 `EffectiveABC.lean`（三项显式 $abc$）
命名空间 `OAI.NumberTheory.ABC.Effective`：
- `radical (n : ℕ) : ℕ := n.primeFactors.prod id`
- **四层指数塔常数（极重要！）**：
  ```lean
  eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
  wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊
  digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
  heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
  cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)
  ```
- 核心定理：
  - `log_radical_bound`：当 `heightThreshold η ≤ Real.log c` 且 `0 < η < 1/2` 时，`(1 - η) * Real.log c < Real.log (radical (a * b * c))`。
  - `explicit_abc_bound`：`(c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)`。
  - `optimal_multiplier` 与 `primrec_optimum`：存在最优常数 `optimum δ` 及原始递归可计算性。

### 2.2 `SharpHigherABC.lean`（高维/多项 $abc$）
命名空间 `OAI.NumberTheory.Vojta.Unbounded`：
- 对 `a : Fin (n+1) → E`（数域 `E / F`）：
  - `tupleHeight a := Height.logHeight a / [E : ℚ]`
  - `radical a`：按对数范数除以 `[E : ℚ]`，对坐标赋值不全相等的素理想各计 **1** 次；
  - `charge F E`：相对分歧项 $T(E/F)$（当 $F = E = \mathbb{Q}$ 时 `charge ℚ ℚ = 0`，`cost u ℚ = 1`）。
- 核心定理 `sharp_higher_abc`：
  对任意 `n ≥ 2`、`ε > 0`、`b ≥ 1`，存在非零齐次多项式 `P : MvPolynomial (Fin n) ℚ`（当 `n = 2` 时 **`P = 1`**），使得对任意 `u > 0` 存在常数 `C`：只要 $\sum_{i=0}^n a_i = 0$、$a_i \ne 0$、**`aeval (a ∘ Fin.castSucc) P ≠ 0`** 且比值域次数 $\le b$，就有：
  $$\operatorname{tupleHeight}(a) \le (1 + \varepsilon)\bigl(\operatorname{radical}(a) + T(E/F)\bigr) + C \cdot \operatorname{cost}(u, F).$$
  **注意**：系数是 $1 + \varepsilon$ 而不是 $(n - 1)$！但在 $n \ge 3$（即 $\ge 4$ 项和）时，**必须显式处理例外超曲面 $P(a_0,\dots,a_{n-1}) = 0$**。

---

## 三、核心数学结构与必须避开的三大坑

### 3.1 坑 1：严禁把普通 3 项 $abc$ 硬套在 $|2^L - 3^n|$ 或一般环上
- **对两项差 $|2^L - 3^n|$**：经典 Baker 对数线性型给出 $|2^L - 3^n| > 2^{L - O((\ln L)^2)}$，渐近**强于** 3 项 $abc$ 的 $2^{L(1-\varepsilon)}$。
- **对一般环方程 $2^L x_0 = 3^n x_0 + D$**：当 $D = \sum_{i=0}^{n-1} 3^{n-1-i} 2^{s_i}$ 接近无平方因子时，3 项 $abc$ 右端 $\operatorname{rad}(x_0 \cdot 6 D)^{1+\varepsilon} \approx (x_0 \cdot 2^L)^{1+\varepsilon}$，比左端 $2^L x_0$ 更大，**平凡失效**。

### 3.2 坑 2：`cutoff δ` 是天文数字级的四层指数塔
- 绝对**不要**试图在计算机上枚举到 `EffectiveABC.cutoff δ`。
- 正确姿势是双轨参数化：
  1. **定理层**：对任意满足 `(C, δ)` 显式不等式的常数接口给出通用符号界 $L \le L_{\max}(m, d, C, \varepsilon)$（直接兼容 `EffectiveABC.cutoff δ`）；
  2. **计算层**：同时在“小常数假设 / 已知无反例区间”（如 `Baker` + LLL + GPU 搜索）上验证数值上界紧致度，绝不把 `cutoff` 当可穷举阈值。

### 3.3 坑 3：必须正面处理 `SharpHigherABC` 的例外超曲面 $P(a) = 0$
- 当把考拉兹 **固定 $m$ 波谷环（$m$-cycle）** 压缩为精确的 **$2m+2$ 项** $\{2,3\}$-单位线性关系时：
  $$2^L x_0 - 3^n x_0 - \sum_{j=1}^m d \cdot 3^{A_j + k_j} 2^{B_j} + \sum_{j=1}^m d \cdot 3^{A_j} 2^{B_j + k_j} = 0$$
  （$d = 1$ 即标准 $3x+1$；$d > 1$ 为广义 $3x+d$，如 $d \in \{5, 7, 11, \dots\}$；$x_0$ 为最小元，$k_j \ge 1$ 为第 $j$ 个上升段长度，$L$ 为总除 2 次数，$n = \sum k_j$ 为总奇步数。）
- **为什么有效多项 $abc$ 在这里有决定性威力**：
  1. 每一项的素因子集合**全部**包含于 `primeFactors(6 * d * x_0)`！因此整条 $(2m+2)$-项方程的对数根基满足：
     $$\operatorname{radical}(a) \le \log(6 d x_0) \quad \text{（甚至对 } \gcd=1 \text{ 归一化后更小）}.$$
  2. 由 **Baker / Rhin / Laurent 两对数线性型**，任何环满足 $2^L / 3^n \approx 1$ 从而 $x_0 \le \exp(O((\ln L)^2))$（对固定 $m, d$，更精确可写出对 $m, d, L$ 的显式表达式）。
  3. **一般位置（$P(a) \ne 0$）**：左端 $\operatorname{tupleHeight}(a) \ge L \log 2 - \log(x_0)$，右端 $(1+\varepsilon)\log(6 d x_0) + C$，立刻压出：
     $$L \log 2 \le (2 + \varepsilon)\log x_0 + (1 + \varepsilon)\log(6d) + C \le O((\ln L)^2) + C'$$
     **左端对 $L$ 线性、右端对 $\ln L$ 仅二次，立刻锁死显式 $L \le L_{\max}(m, d, C, \varepsilon)$！**
  4. **例外位置（$P(a) = 0$）**：
     - 4 项方程（$m = 1$，广义 Steiner 电路 / 1-cycle）：直接调用 `MinimalFourTermException.lean` 给出的可计算例外曲线方程，结合 $\{2,3\}$-单位性显式排除；
     - 一般 $2m+2$ 项（$m \ge 2$）：必须检查是否可退化为更短子零和（归纳至 $m' < m$），或是否落入有限个由 $P$ 决定的可计算子簇（调用 `EffectiveVojta.lean` 接口）。
- **明确边界**：当 $m$ 不固定（一般环 $m = \Theta(n)$）时，多项 $abc$ 的项数 $n+1 = 2m+2 \to \infty$，常数 $C(m, \varepsilon)$ 爆炸；此外 $abc$ 对**发散轨道**与**自然密度**（如 `Global29–97`）目前没有已知直接桥梁。

---

## 四、分阶段可执行路线（建议 1 周 MVP）

### Stage 0（第 1 天）：接口抓全 + 广义 $3x+d$ 数值排雷
1. 从 `openai/math` 只读拉取并保存以下 4 个 Lean 声明文件到参考目录（**不要**修改 `/home/canary/Documents/Codex/`）：
   - `EffectiveABC.lean`
   - `SharpHigherABC.lean`
   - `MinimalFourTermException.lean`
   - `EffectiveVojta.lean`
2. 明确 `SharpHigherABC.lean` 中的 `radical` 定义对“所有坐标同时整除同一个素因子 $p$”时的抵消机制，以及 $C$ 对 `n, ε` 的显式/非显式依赖（**重要核查点**：`sharp_higher_abc` 中 `∃ C : ℝ` 是存在性陈述，若需要显式数值界，需核查 `EffectiveVojta.lean` 是否给出可计算常数！）。
3. **强制数值排雷（$\ge 10^8$ 样本）**：在 `scripts/` 下编写 C++17 多线程脚本，枚举/校验 $d \in \{1, 5, 7, 11, 13, 17, 19, 23\}$ 的 1-cycle 与 2-cycle 环，**确认能精确找回已知非平凡环**（例如 $3x+5$ 的 `1 → 4 → 2 → 1` 与 `19 → 31 → 49 → 37 → 14 → 7 → 13 → 10 → 5 → 10...` 等已知环，先用脚本实测确认！），防止定理陈述写错条件导致假命题。

### Stage 1（第 2–3 天）：首个可交付里程碑 — 4 项方程条件显式界
1. 先拿最干净的 4 项方程开刀：
   $$2^L x_0 - 3^n x_0 - d \cdot 3^n + d \cdot 2^n = 0 \quad (\text{1-cycle，Steiner 方程})$$
   或两段变体：
   $$a_0 + a_1 + a_2 + a_3 = 0, \quad a_i \in \pm d \cdot \{2^u 3^v, 2^u 3^v x_0\}.$$
2. 尝试两条路径哪个更紧/更干净：
   - **子路径 1a**：把两项合并后套 `EffectiveABC`（验证是否因缺少公因子而平凡失效，写成负结果对照）；
   - **子路径 1b**：套 `SharpHigherABC`（$n=3$）+ `MinimalFourTermException` 处理例外曲线，在 `CollatzLab/` 中形式化零 `sorry` 条件定理（**以假设参数形式引入接口，不用 `axiom`**）。
3. 验证 `lake build` 返回码 `0`、零警告、零 `sorry`，`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`。

### Stage 2（第 4–7 天）：主力定理 — 固定 $m$-cycle 条件显式界
1. 推导并形式化 `m`-cycle 的 $(2m+2)$-项 $\{2,3\}$-单位零和恒等式（可参考已有 `CollatzLab/` 中的 Eliahou / Simons–de Weger 基础模块）。
2. 建立“子零和极小分解 + 一般位置 `P(a) ≠ 0` + 例外超曲面归纳”框架。
3. 结合显式 $x_0 \le F(m, d, L)$（可用假设形式接入两对数 Baker 下界，或直接证明纯初等版在局部有效）给出显式不等式：
   $$L \le L_{\max}(m, d, C, \varepsilon).$$
4. **注意**：若 `EffectiveVojta` / `SharpHigherABC` 对 $m \ge 2$ 的常数 $C$ 不可计算（仅存在性），则本阶段定理应诚实表述为“**存在仅依赖 $(m, d)$ 的有限界 / 对给定常数 $C$ 的显式界**”，切勿夸大！

### Stage 3（长期观察，非本周期阻塞项）
- 跟踪数论社区（如 Terence Tao、Andrew Sutherland、Kevin Buzzard 等）在未来几周对 `The-abc-conjecture-December-11-2026/paper.pdf` 82 页证明的解读：重点盯它如何在整数里用**类多项式坐标 / 张量重因子度量**替代求导，评估该技巧能否脱离 $abc$ 结论本身，直接约束 Collatz 的 $2$-adic / $3$-adic 加乘耦合。

---

## 五、验收标准与止损红线

### 验收标准
- 每个 `.lean` 模块必须通过 `lake build`（返回码 0、零 Linter 警告、零 `sorry`、零 `native_decide`、零自定义 `axiom`）。
- `#print axioms` 输出必须仅限 `[propext, Classical.choice, Quot.sound]`。
- 若提出任何显式数值排除区间（如 $3x+d$ 无某类环），必须先在 `scripts/` 用 C++17 多线程或 GPU 完成 $\ge 10^8$ 样本校验并留存日志。
- 若产出独立可发短文，须清楚注明“Conditional on `openai/math` Family 383 statement X (Lean-compiled, pending full human peer review)”。

### 止损红线（避免陷入无效内耗）
- **第 1 轮核查若发现 `SharpHigherABC` 与 `EffectiveVojta` 的例外集/常数 `C` 无法有效约束 `m ≥ 2` 的退化子零和**：立刻收缩到 **Stage 1（4 项 1-cycle / $3x+d$ 广义 Steiner 电路 + `MinimalFourTermException`）** 并干净收口发表，不要在不可解的多变量代数簇消元上空转超过 2 轮。
- 始终遵守“不修改 `/home/canary/Documents/Codex/`”与单模块编译连续失败 $\ge 3$ 次时调用 `ask_deepseek.py` 辅助排查的规则。
