# Route A (`EffectiveABC` / `SharpHigherABC` → Generalized `3x+d` Cycles) arXiv 投稿检查清单

- **主分类 / 交叉分类**：`math.NT`（Number Theory）主投，`cs.LO`（Logic in Computer Science）交叉分类
- **手稿文件**：[route_a_abc_collatz.tex](route_a_abc_collatz.tex)（单文件自包含，内联 `thebibliography`，14 篇参考文献，无外部图片或 BibTeX 依赖，直接兼容 arXiv `pdfLaTeX` 与 Tectonic 编译管线）
- **本地预览 PDF**：[route_a_abc_collatz.pdf](route_a_abc_collatz.pdf)（**9 页**，`144.69 KiB`，Tectonic 零错误、零警告、零 Overfull/Underfull `\hbox` 编译通过）
- **对应 Lean 4 源码（`CollatzLab/`，Lean v4.36.0 / Mathlib v4.36.0）**：
  - [GenCollatzCycle.lean](../CollatzLab/GenCollatzCycle.lean)
  - [EffectiveABCCycle.lean](../CollatzLab/EffectiveABCCycle.lean)
  - [FourTermExceptionCycle.lean](../CollatzLab/FourTermExceptionCycle.lean)（已修复审校指出的 `1 < c < 2` 前提空真并新增三次反例负对照 `fourTermEstimate_outside_diag_conic12_false_of_lt_three`）
  - [MCycleSubsumStructure.lean](../CollatzLab/MCycleSubsumStructure.lean)（`v1.1.0` 新增显式 2-adic 赋值 `genMCycleV2`、全 $m \ge 1$ 无条件全尺寸无真零子集和定理 `genMCycleTuple_no_proper_vanishing_subsum` 与 $m=1$ 全部 14 真子集推论 `genOneCircuitTuple_no_proper_vanishing_subsum`）
- **对应 C++17 / Python 数值验证结果（累计 $3 \times 10^8$ 正奇数样本，24 线程，128-bit，0 溢出 / 0 违例）**：
  - Round 41：[route_a_gen3xd_verify_results.json](../scripts/route_a_gen3xd_verify_results.json)
  - Round 42：[route_a2_four_term_verify_results.json](../scripts/route_a2_four_term_verify_results.json)
  - Round 43：[route_a3_mcycle_subsum_verify_results.json](../scripts/route_a3_mcycle_subsum_verify_results.json)
  - Round 44：[route_a4_v2_check.py](../scripts/route_a4_v2_check.py)（全部 180 环、`max_m=25`，`v2_violations=0`）
- **正式归档与 Zenodo DOI**：[`aaddbda/collatz-abc-cycles-lean`](https://github.com/aaddbda/collatz-abc-cycles-lean)（目标发布 Release `v1.1.0`，Zenodo Concept DOI [`10.5281/zenodo.25600861`](https://doi.org/10.5281/zenodo.25600861)）
- **上游参考归档**：[docs/references/openai_math_383/](../docs/references/openai_math_383/)（只读参考，未添加任何自定义 `axiom`）
- **学术边界声明**：截至 2026-12-24，`openai/math` Family 383 的 Lean 4 形式化已零 `sorry` 独立编译通过，但**仍待完整传统人类同行评议**。本稿所有依赖 Family 383 的定理均为显式纯 `Prop` 条件归约，不声称无条件解决 $abc$ 猜想或考拉兹猜想；同时明确标注两处未在 Lean 内核证毕的接口接缝（`Four.Estimate` $\overline{\mathbb{Q}} \to \mathbb{Q}^2$ 特化，以及 Brownawell–Masser 1986 推出 $c > 3$ 时无高次曲线）。本工作无条件奇数与全 $\mathbb{N}$ 密度增量均为 `0`。

---

## 投稿表单元数据（可直接复制）

- **Title**：
  `Conditional Explicit Bounds for Generalized 3x+d Cycles via the openai/math Family 383 Interfaces`
- **Authors**：
  `Wangchaohong Ke`（单位：`East China University of Science and Technology`，邮箱：`kewangchaohong@gmail.com`）
- **Primary / Cross-list**：
  Primary: `math.NT`; Cross-list: `cs.LO`
- **MSC 2020**：
  `11B83, 11J86, 11Y50, 68V20`
- **Comments**：
  `9 pages, 3 tables, 14 references. Formalized in Lean 4.36.0 (Mathlib v4.36.0); full repository build 7740 jobs (standalone Route A subset 7185 jobs), zero sorry, zero native_decide, zero custom axioms; all 84 public theorems/lemmas depend only on subsets of [propext, Classical.choice, Quot.sound]. All openai/math Family 383 statements are encoded verbatim as pure-Prop parameters (pending full human peer review). Includes three multi-threaded C++17 audits totaling 3e8 odd samples with 0 overflows and 0 violations. Code and receipts: https://doi.org/10.5281/zenodo.25600861 (release v1.1.0)`
- **License**：
  `CC BY 4.0` 或 `arXiv.org perpetual, non-exclusive license`

### Plain-text Abstract（无 LaTeX 宏，直接粘贴至 arXiv 摘要框）

> We formalize in Lean 4.36 (zero sorry, zero native_decide, zero custom axioms) a suite of explicit conditional reductions from the public Diophantine interfaces of openai/math Family 383 (EffectiveABC, SharpHigherABC, and MinimalFourTermException) to finiteness and explicit length bounds for cycles of the generalized compressed Collatz maps T_d(n) = n/2 (n even), (3n+d)/2 (n odd), with odd d >= 1. For 1-circuits, a 2-adic q-reduction yields an exception-free and Baker-free bound from ordinary three-term effective abc, contrasted against a formalized negative control showing why naive three-term abc is vacuous. In the four-term affine model (m = 1), we prove unconditionally that every generalized 3x+d 1-circuit avoids both the 3 degree-1 vanishing-subsum lines L_1 and all 12 degree-2 Browkin-Brzezinski/Vojta conics L_2 (a_k^2 = 4 a_i a_j). We also formalize a cubic rational counterexample showing that for every c < 3, the four-term radical bound outside only L_1 union L_2 is strictly false over Q, so Baker-free bounds for 1 < c < 2 explicitly avoid a residual higher-degree exceptional set E_hi, while Baker-combined bounds for c > 3 (including the Brownawell-Masser regime c = 4) require no extra generic-position assumption beyond L_1. For general m-cycles, we derive the exact (2m+2)-term {2,3}-unit zero-sum identity, prove generic-position finiteness outside the existential exceptional hypersurface P(a) = 0, establish primitive cycle reduction (d, x) -> (d/g, x/g) with g = gcd(x_0, d) achieving exact tuple gcd = 1 (sharpening both the 1-circuit and m-cycle conditional bounds by a full log d), and prove unconditionally for all m >= 1 that the (2m+2)-term tuple admits no vanishing proper subsum of any cardinality (1 <= |S| <= 2m+1), via an exact 2-adic valuation profile whose only collision is at {1, 2} (yielding all 14 proper subsets of 1-circuits as a corollary). We also include a cumulative 3e8-odd-sample C++17 numerical audit (including an exact 128-bit meet-in-the-middle proper-subsum audit across 172 cycles with m <= 11 finding zero vanishing proper subsums, and a v2-profile check across all 180 cycles up to m = 25) and assess the structural obstructions separating fixed-m cycle bounds from unbounded-m cycles and divergent orbits. As of December 24, 2026, openai/math Family 383 has compiled zero-sorry in Lean 4 but remains pending full traditional human peer review; we make no unconditional claim regarding the abc conjecture or the Collatz conjecture.

---

## 本地重编译命令

```bash
cd paper_route_a
tectonic route_a_abc_collatz.tex
```

## 状态核对

- [x] 作者署名、单位与邮箱（`Wangchaohong Ke` / `East China University of Science and Technology` / `kewangchaohong@gmail.com`）
- [x] 单文件自包含 `.tex`（内联 `thebibliography`，14 篇参考文献，含 Brox 2000 & Hercher 2023，零外部依赖）
- [x] 审校重大漏洞闭环：`E_hi` 显式写入两条 `1 < c < 2` 定理，并新增形式化负对照 `fourTermEstimate_outside_diag_conic12_false_of_lt_three`
- [x] 接口接缝声明：`Four.Estimate`（$\overline{\mathbb{Q}} \to \mathbb{Q}^2$）与 Brownawell–Masser (1986) $c > 3$ 均已在 Remark 4.3 如实标明
- [x] `v1.1.0` 全尺寸无真零子集和升级：`genMCycleTuple_no_proper_vanishing_subsum` 与 `genOneCircuitTuple_no_proper_vanishing_subsum` 编译通过
- [x] Tectonic 编译检查（9 页, 0 errors, 0 warnings, 0 overfull/underfull `\hbox`, 0 undefined refs/citations）
- [x] Lean 4 全量 `lake build` 通过（全仓 `7740 jobs` / 独立 Route A 子集 `7185 jobs`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`）
- [x] `#print axioms` 核验全部 84 条公开定理/引理仅含 `[propext, Classical.choice, Quot.sound]` 子集
- [x] 三套 C++17 数值验证全部 `verified = 1`, `overflow = 0`, `violations = 0`（累计 $3 \times 10^8$ 正奇数）
