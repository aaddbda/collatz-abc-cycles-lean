# 路线 A 独立交叉审校意见与修订清单（供路线 A Agent 交接）

> **审校对象**：[route_a_review_bundle_2026-12-24.zip](file:///home/canary/antigravity/route_a_review_bundle_2026-12-24.zip)（Rounds 41–43：`GenCollatzCycle.lean`、`EffectiveABCCycle.lean`、`FourTermExceptionCycle.lean`、`MCycleSubsumStructure.lean`、8 页论文 `route_a_abc_collatz.{tex,pdf}` 及三套 C++17 核验脚本）
> **包 SHA-256**：`111a5145d96633c78c26963a50e1a102a0661aa6606b9587f9538c57376836ef`
> **审校日期**：2026-12-24
> **审校结论**：工程质量与 Lean 4 形式化水准极高（**零 `sorry`、零 `native_decide`、零自定义 `axiom`**），但抓出 **1 项投稿前必须修复的“前提空真（Vacuity）”致命数学漏洞** + **3 项中/轻度修订意见**。按本清单修完一轮后，即可作为高质量条件归约短文投递 arXiv（`math.NT` + `cs.LO`）。

---

## 一、独立复验回执

| 核验项 | 独立复验结果 |
|---|---|
| `SHA256SUMS.txt` 全包校验 | **62/62 全部 `OK`**；包内 4 个 `.lean` 文件与工作区 `CollatzLab/` **逐字节一致** |
| `lake build`（4 个 Route A 模块） | **`Build completed successfully (7185 jobs)`**，0 errors / 0 warnings |
| `#print axioms`（`verify_route_a_axioms.lean`） | **75/75 条公开定理/引理与 `receipts/axioms_audit.txt` 逐字一致**，全部仅依赖 `[propext, Classical.choice, Quot.sound]` 子集 |
| 卫生检查 | 零 `sorry` / `axiom` / `native_decide` / `unsafe` / `implemented_by`，代码行长 $\le 100$ |
| Table 2 数值锚点抽检 | $d=13, x_0=211, n=5, b=3$：$(2^8-3^5)\cdot 211 = 13(3^5-2^5)$，$q_3 = \log 256 / \log 78 = 1.272790$；$d=59, x_0=133, n=6, b=4$ 精确一致 |

---

## 二、重大漏洞（Critical Finding — arXiv 投稿前必须修复）

### 前提空真：`FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ` 在 `1 < c < 2` 上恒为假

- **涉及位置**：
  - `CollatzLab/FourTermExceptionCycle.lean:603–613`：`gen_one_circuit_bound_of_fourTerm_outside_diag_conic12`
  - `CollatzLab/MCycleSubsumStructure.lean:651–694`：`gen_one_circuit_bound_primitive_of_fourTerm_outside_diag_conic12`
  - `paper/route_a_abc_collatz.tex`：`Abstract`、`Theorem 4.2(1)`、`Corollary 6.3(2)`
- **数学反例（已用 Python 实测验证）**：
  在 4 项平面上，排除了 3 条一次线 $\mathcal{L}_1$ 与 12 条二次曲线 $\mathcal{L}_2$ 后，**仍存在次数 $\ge 3$ 的有理例外曲线**（例如 $g=0, m=3, r=3$ 的三次曲线 $1 + (t-1)^3 - t^3 + 3t(t-1) = 0$，其在 `MinimalFourTermException.lean` 的 `Box c s` 中满足 $3 \ge c(3-2) \iff c \le 3$）。
  取 $t = 2^k$（任意整数 $k \ge 5$）：
  $$a(k) = \bigl(1,\; (2^k - 1)^3,\; -2^{3k},\; 3 \cdot 2^k (2^k - 1)\bigr)$$
  1. 严格满足 $\sum a_i = 0$、全部非零、$\gcd = 1$；
  2. **不在 $\mathcal{L}_1$**（无 2 项零和），也**不在 $\mathcal{L}_2$**（不满足任何 $a_k^2 = 4a_ia_j$）；
  3. 高度 $h(a(k)) = 3k\log 2$，根基 $\operatorname{rad}(a(k)) \le \log\bigl(6(2^k - 1)\bigr) < \log 6 + k\log 2$；
  4. Python 实测比值 $h/\operatorname{rad}$：
     | $k$ | `in L1` | `in L2` | $h(a(k))$ | $\log\operatorname{rad}(a(k))$ | $h/\operatorname{rad}$ |
     |---:|:---:|:---:|---:|---:|---:|
     | `5` | `False` | `False` | `10.3972` | `5.2257` | `1.9896` |
     | `10` | `False` | `False` | `20.7944` | `7.6236` | **`2.7276`** |
     | `15` | `False` | `False` | `31.1916` | `12.1889` | `2.5590` |
     | `20` | `False` | `False` | `41.5888` | `12.9467` | **`3.2123`** |
     | `25` | `False` | `False` | `51.9860` | `19.1204` | `2.7189` |
  5. 当 $k \to \infty$ 时，$h(a(k)) - c \cdot \log\operatorname{rad}(a(k)) \ge (3 - c)k\log 2 - c\log 6 \to +\infty$。因此对**任意 $c < 3$**（包含定理所写的全部 $1 < c < 2$），假设 `FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ` **在 $\mathbb{Q}$ 上严格为假**，两条定理虽形式正确却属于“$False \implies \text{结论}$”的空真命题。
- **对比验证**：`Theorem 4.2(2)` 中的 **`c = 4`（以及任意 `c > 3`）无空真**！因为按 Brownawell–Masser (1986)，4 项非退化曲线（$\notin \mathcal{L}_1$）满足 $m \le \binom{3}{2}(2g - 2 + r) = 3(2g - 2 + r)$，故对 $c > 3$，`Box c s` 在 $\mathcal{L}_1^c$ 上确为空集。

### 精确修复方案（必须执行）
1. **保留**两条无条件排除定理（完全正确且证明漂亮）：
   - `genOneCircuit_not_mem_diagLocus`（排除 $\mathcal{L}_1$）
   - `genOneCircuitTuple_no_conic12` / `genOneCircuit_not_mem_conic12Locus`（排除 $\mathcal{L}_2$）
2. **改写**两条 `outside_diag_conic12` 定理，显式纳入高次例外集 `E_hi : Set (Fin 2 → ℚ)`：
   - `gen_one_circuit_bound_of_fourTerm_outside_diag_conic12`（及本原版 `gen_one_circuit_bound_primitive_of_fourTerm_outside_diag_conic12`）改为假设：
     - `FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus ∪ E_hi)ᶜ`
     - 并显式要求 `genOneCircuitAffine d x n b ∉ E_hi`（或改名 `..._outside_diag_conic12_and_hi`）。
3. **新增负对照引理（强烈建议，大幅加分）**：
   - 仿照 `naive_three_term_abc_vacuous`，在 `FourTermExceptionCycle.lean` 中把上述三次有理点族 $a(k) = (1, (2^k-1)^3, -2^{3k}, 3\cdot 2^k(2^k-1))$ 形式化为：
     ```lean
     theorem fourTermEstimate_outside_diag_conic12_false_of_lt_three {c : ℝ}
         (hc_lt : c < 3) :
         ¬ FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ
     ```
   - 论文中同步说明：在 $1 < c \le 3$ 区间仍存在次数 $\ge 3$ 的有理例外曲线（以 $1+(t-1)^3-t^3+3t(t-1)=0$ 为显式见证），本工作已无条件排除 $\mathcal{L}_1 \cup \mathcal{L}_2$；**零额外一般位置假设**的完整 4 项界由 `c = 4`（或任意 $c > 3$）+ Baker 定理（Theorem 4.2(2)）给出。
4. **同步更新**：`Abstract`、`Theorem 4.2(1)`、`Corollary 6.3(2)`、`Table 3`、`ARXIV_CHECKLIST.md` 与 `verify_route_a_axioms.lean`。

---

## 三、经核实完全扎实的 4 项核心亮点（保留不动）

1. **Track 1a：2-adic $q$-约简 + 纯 3 项 `EffectiveABC`（最大亮点）**：
   `x + d = 2^n q ⇒ (2^(n+b) - 3^n) q = d(2^b - 1) ⇒ Δ ≤ d·2^b`，结合 `2^(5b) < (1+d)^5 · 2^(3n)` 对任意 `0 < δ < 5/3`（含 `δ = 1`）给出**无例外、无 Baker** 的显式界；搭配 `naive_three_term_abc_vacuous` 负对照，极其干净。
2. **Track 2：`0 < ε < 1` 无 Baker 抵消 + 真实 Mathlib 桥接**：
   `oaiCharge_rat_rat`、`oaiCost_rat`、`oaiTupleHeight_int_ge`、`oaiRadical_int_le_log_rad` 全部基于真实 Mathlib `NumberField` / `Height.logHeight` / `HeightOneSpectrum` 证明；`ε log x₀ < ε(L log 2 + log(md))` 抵消严谨。
3. **12 条二次有理曲线的无条件排除（`genOneCircuitTuple_no_conic12`）**：
   符号滤波（8 组）+ 2-adic 奇偶（3 组）+ `n=1` 时 `2^(1+b)=12` 矛盾（1 组），完整无漏。
4. **Round 43 本原约简 + 全 `m ≥ 1` 零 2-项子和排除（`MCycleSubsumStructure.lean`）**：
   `g = gcd(x₀, d)` 整除全部波谷、约简后元组精确 `gcd = 1`（省去一个 `log d`），且四分支完整排除了所有 `m ≥ 1` 的 2-项零子和。

---

## 四、3 项中/轻度修订意见（建议一并完成）

1. **补齐关键前人文献引用**：
   - 论文目前未引用 **Brox (2000)**（T. Brox, *Collatz cycles with few descents*, Acta Arith. **92** (2000), 181–188，早已用 Baker 方法无条件证明每个固定 $m$ 仅有有限个 $3x+1$ 的 $m$-cycle）与 **Hercher (2023)**（C. Hercher, *There are no Collatz $m$-cycles with $m \le 91$*, J. Integer Seq. **26** (2023), Article 23.3.5）。
   - 请在 Section 1 明确引用，准确界定本文贡献为：**基于 Family 383 `abc`/Vojta 接口的 Baker-free 显式条件归约、一般 `3x+d` 族与全链路 Lean 4 形式化**，避免审稿人批评忽视已知无条件有限性结果。
2. **如实标注两处尚未形式化的接口接缝**：
   - 当前 Lean 中的 `FourTermEstimate c S` 是直接定义在 `Fin 2 → ℚ` 上的特化，尚未在 Lean 内核中证明：
     - (a) 上游 `OAI.NumberTheory.Vojta.Unbounded.Four.Estimate`（在 `qbar` 上）蕴含 `FourTermEstimate`；
     - (b) Brownawell–Masser (1986) 推出 `exceptional 4 = fourTermDiagLocus`。
   - 请在 Section 4 明确将这两步标注为“接口特化 / 经典文献前提”，与已内核证毕的定理清晰区分。
3. **投稿前元数据与构建数细节**：
   - `paper/route_a_abc_collatz.tex:21` 作者占位符 `\author{CollatzLab}` 替换为正式署名：`Wangchaohong Ke`（East China University of Science and Technology, `kewangchaohong@gmail.com`）。
   - `paper/route_a_abc_collatz.tex:489` 中 `7740 jobs` 注明为“full repository `CollatzLab` build”（审校包独立构建为 `7185 jobs`）。

---

## 五、修订轮次验收清单

- [ ] 改写 `gen_one_circuit_bound_of_fourTerm_outside_diag_conic12` 及其本原版，显式引入高次例外集 `E_hi` 并要求 `∉ E_hi`。
- [ ] 新增并编译通过负对照定理 `fourTermEstimate_outside_diag_conic12_false_of_lt_three`（`∀ c < 3, ¬ FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ`）。
- [ ] 同步修订 `paper/route_a_abc_collatz.tex`（`Abstract`、`Section 1`、`Section 4`、`Theorem 4.2(1)`、`Corollary 6.3(2)`、`Table 3`、作者信息、Brox 2000 & Hercher 2023 引用、两处接缝说明）并重新用 `tectonic` 编译出 0 error / 0 warning / 0 overfull 的 PDF。
- [ ] 重新运行 `lake build`（0 errors / 0 warnings / 0 `sorry` / 0 `native_decide`）、`verify_route_a_axioms.lean`（全部新增与修改定理仅依赖 `[propext, Classical.choice, Quot.sound]` 子集），并重打包更新审校包与 `SHA256SUMS.txt`。
