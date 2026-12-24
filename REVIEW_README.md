# Route A Review Bundle (`2026-12-24`, Rounds 41–43b — Post-Review Revision)

> **Conditional Explicit Bounds for Generalized `3x+d` Cycles via the `openai/math` Family 383 Interfaces**  
> **作者 / Author**：Wangchaohong Ke（East China University of Science and Technology, `kewangchaohong@gmail.com`）

---

## 0. 本版审校修订记录 / Post-Review Changelog (Round 43b)

本包已针对 [docs/REVIEW_ROUTE_A_FOR_AGENT.md](docs/REVIEW_ROUTE_A_FOR_AGENT.md) 的全部 4 项意见逐项闭环修订：

1. **[Critical — 已修复] `1 < c < 2` 前提空真漏洞 + 形式化三次反例负对照**：
   - 保留 `genOneCircuit_not_mem_diagLocus`（排除 $\mathcal{L}_1$）与 `genOneCircuitTuple_no_conic12` / `genOneCircuit_not_mem_conic12Locus`（排除 $\mathcal{L}_2$）。
   - 将 `FourTermExceptionCycle.lean` 与 `MCycleSubsumStructure.lean` 中的两条 `outside_diag_conic12` 定理改写为 `..._outside_diag_conic12_and_hi`，显式纳入残余高次例外集 `E_hi : Set (Fin 2 → ℚ)` 并要求 `genOneCircuitAffine d x n b ∉ E_hi`。
   - 新增 Lean 4 负对照定理 `fourTermEstimate_outside_diag_conic12_false_of_lt_three`（`∀ c < 3, ¬ FourTermEstimate c (fourTermDiagLocus ∪ fourTermConic12Locus)ᶜ`）及 `oaiRadical_nonneg`，完整形式化三次有理点族 $a(k) = (1, (2^k-1)^3, -2^{3k}, 3\cdot 2^k(2^k-1))$（$k \ge 4$）。
2. **[文献 — 已补齐]** 在论文 Section 1 与参考文献中补引 **Brox (2000)** 与 **Hercher (2023)**（共 14 篇参考文献），准确界定本文相对已知无条件 Baker 固定-$m$ 有限性结果的贡献定位。
3. **[接缝 — 已声明]** 在论文 `Remark 4.3` 中显式标注两处未在 Lean 内核证毕的接口接缝：（a）上游 `OAI.NumberTheory.Vojta.Unbounded.Four.Estimate`（$\overline{\mathbb{Q}}$）特化为 `FourTermEstimate`（$\mathbb{Q}^2$）；（b）经典 Brownawell–Masser (1986) 推出 $c > 3$ 时无高次曲线。
4. **[元数据 — 已更新]** 论文作者署名更新为 `Wangchaohong Ke`（East China University of Science and Technology, `kewangchaohong@gmail.com`）；明确标注全仓 `CollatzLab` 构建为 `7740 jobs`、本审校包独立 Route A 子集构建为 `7185 jobs`。

---

## 1. 学术边界 / Academic Boundary

1. 截至 `2026-12-24`，`openai/math` Family 383 的 Lean 4 形式化虽已零 `sorry` 独立编译通过，但**仍待完整传统人类同行评议**。
2. 本包内全部依赖 Family 383 的定理均为**显式纯 `Prop` 参数化的条件归约**，绝不使用自定义 `axiom`、`sorry` 或 `native_decide`。
3. 我们**不声称**无条件解决了 $abc$ 猜想或考拉兹猜想；本工作对标准考拉兹映射 $T_1$ 的**无条件奇数密度与全 $\mathbb{N}$ 密度增量均为 `0`**。
4. 本包仅含源代码、文档、论文 PDF 与经核验 JSON 结果，不包含预编译二进制可执行文件。

---

## 2. 目录结构 / Bundle Layout

```text
route_a_2026-12-24/
├── REVIEW_README.md                      # 本审校说明（含 Round 43b 修订记录）
├── SHA256SUMS.txt                        # 全包所有文件的 SHA-256 校验清单
├── paper/
│   ├── route_a_abc_collatz.pdf           # 9 页论文成品（Tectonic 0 error / 0 warning / 0 overfull）
│   ├── route_a_abc_collatz.tex           # 单文件自包含 LaTeX 源码（14 篇内联参考文献）
│   └── ARXIV_CHECKLIST.md                # arXiv 投稿元数据、纯文本摘要与状态核对表
├── lean/                                 # 可独立 lake build 的 Route A 子工程（Lean v4.36.0）
│   ├── lean-toolchain                    # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                     # Mathlib v4.36.0, mathlibStandardSet = true
│   ├── lake-manifest.json                # 锁定依赖版本
│   ├── CollatzLab.lean                   # 独立导出 4 个 Route A 模块
│   ├── verify_route_a_axioms.lean        # 全部 77 条公开定理/引理的 #print axioms 审计脚本
│   └── CollatzLab/
│       ├── GenCollatzCycle.lean          # [Route A] R41（860 行，26 定理/引理）
│       ├── EffectiveABCCycle.lean        # [Route A] R41（989 行，20 定理/引理）
│       ├── FourTermExceptionCycle.lean   # [Route A] R42+R43b（979 行，18 定理/引理）
│       ├── MCycleSubsumStructure.lean    # [Route A] R43+R43b（699 行，13 定理/引理）
│       └── <23 个传递依赖 .lean 文件>     # （含 Conv1M/ 分片，确保可独立编译）
├── scripts/                              # 三套 24 线程 C++17 (128-bit) 源码与结果
│   ├── route_a_gen3xd_verify.cpp / _results.json
│   ├── route_a2_four_term_verify.cpp / _results.json
│   └── route_a3_mcycle_subsum_verify.cpp / _results.json
├── docs/
│   ├── ROUTE_A_EFFECTIVE_ABC_COLLATZ_HANDOFF.md
│   ├── ROUTE_A_STAGE0_AUDIT.md
│   ├── REVIEW_ROUTE_A_FOR_AGENT.md       # 首轮独立交叉审校报告存档
│   └── references/openai_math_383/       # 只读归档上游 Family 383 参考文件（5 份）
└── receipts/
    ├── axioms_audit.txt                  # 全部 77 条公开定理/引理实时 #print axioms 输出
    └── hygiene_audit.txt                 # 行长 (≤100)、禁词扫描与工具链版本回执
```

---

## 3. 独立复现命令 / Independent Reproduction Commands

```bash
sha256sum -c SHA256SUMS.txt

cd lean
lake exe cache get        # optional: download prebuilt Mathlib oleans
lake build                # ~7185 jobs standalone (full repo: 7740 jobs)
lake env lean verify_route_a_axioms.lean

cd ../paper
tectonic route_a_abc_collatz.tex
```

---

## 4. 关键实测摘要 / Verified Metrics Summary

| 项目 | 指标 |
| :--- | :--- |
| Lean 4 构建 | 全仓 `7740 jobs` / 独立 Route A 子集 `7185 jobs`，0 errors, 0 warnings |
| Route A 新增 Lean 模块 | 4 个文件，`3,527` 行，`max_len ≤ 100`，零 `sorry` / `axiom` / `native_decide` |
| Route A 公开定理/引理 | **`77` 条**（`#print axioms` 全部仅含 `[propext, Classical.choice, Quot.sound]` 子集） |
| C++17 累计奇样本 | `3 × 10^8`（R41 `1e8`, R42 `1e8`, R43 `1e8`），0 溢出 / 0 违例 |
| R43 真子集和审计 | `172` 个 `m ≤ 11` 环（`68` 个 `m=1`, `104` 个 `2≤m≤11`），`proper_hits = 0` |
| 论文成品 | **`9` 页 PDF（`138.40 KiB`）**，14 篇参考文献，Tectonic 0 error / 0 warning / 0 overfull/underfull `\hbox` |
| 无条件密度增量 | 奇数密度 = `0`，全 $\mathbb{N}$ 密度 = `0` |
