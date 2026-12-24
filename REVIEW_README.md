# Route A `v1.1.0` Review Bundle (`2026-12-24`, Round 44 Final Closure)

> **Conditional Explicit Bounds for Generalized `3x+d` Cycles via the `openai/math` Family 383 Interfaces**  
> **作者 / Author**：Wangchaohong Ke（East China University of Science and Technology, `kewangchaohong@gmail.com`）  
> **基线仓库**：[`aaddbda/collatz-abc-cycles-lean`](https://github.com/aaddbda/collatz-abc-cycles-lean)（Concept DOI [`10.5281/zenodo.25600861`](https://doi.org/10.5281/zenodo.25600861)）

---

## 0. `v1.1.0` 升级摘要（Round 44 封箱轮）

在 `v1.0.1`（77 条公开定理/引理）的基础上，本轮按 `docs/ROUTE_A_V1_1_HANDOFF.md` 完成**外科手术级封箱升级**（未改动 `GenCollatzCycle.lean`、`EffectiveABCCycle.lean`、`FourTermExceptionCycle.lean` 或 `/home/canary/Documents/Codex/`）：

- 在 `lean/CollatzLab/MCycleSubsumStructure.lean` 新增 1 个公开定义与 **7 条公开定理/引理**（全库累计 **84 条公开定理/引理**）：
  1. `genMCycleV2`：显式 2-adic 赋值函数（$v_2(a_0)=L, v_2(a_1)=0, v_2(a_{2+j})=B_j, v_2(a_{2+m+j})=B_j+r_j$）；
  2. `genMCycleTuple_v2_exact`：精确整除性 $2^{v_2} \mid a_i$ 且 $2^{v_2+1} \nmid a_i$；
  3. `genMCycleV2_eq_zero_iff`：$v_2(a_i) = 0 \iff i \in \{1, 2\}$；
  4. `genMCycleV2_eq_imp_one_two`：除唯一碰撞对 $\{1, 2\}$ 外其余 $2m$ 项 2-adic 赋值两两严格互异；
  5. `genMCycleV2_injOn_of_not_both_one_two` 与 `genMCycleTuple_sum_ne_zero_of_injOn_v2`；
  6. **`genMCycleTuple_no_proper_vanishing_subsum`**（主定理）：对所有 $m \ge 1$、所有奇数 $d \ge 1$、所有非空真子集 $1 \le |S| \le 2m+1$，$\sum_{i \in S} a_i \ne 0$；
  7. **`genOneCircuitTuple_no_proper_vanishing_subsum`**（$m=1$ 特化）：1-circuit 四元组全部 14 个非空真子集和均严格非零（严格强于 $\mathcal{L}_1$ 排除）。
- 轻量脚本 `scripts/route_a4_v2_check.py` 复核全部 180 个广义周期环（`max_m = 25`）：`v2_violations = 0`、`verified = 1`。
- 论文 `paper/route_a_abc_collatz.{tex,pdf}` 已同步升级至 `v1.1.0`（**9 页，`144.70 KiB`**，Tectonic **0 error / 0 warning / 0 overfull / 0 underfull**），`ARXIV_CHECKLIST.md` 同步更新。

---

## 1. 学术边界 / Academic Boundary

1. 截至 `2026-12-24`，`openai/math` Family 383 的 Lean 4 形式化虽已零 `sorry` 独立编译通过，但**仍待完整传统人类同行评议**。
2. 全部依赖 Family 383 的定理均为显式纯 `Prop` 参数化的条件归约；零自定义 `axiom`、零 `sorry`、零 `native_decide`。
3. 不声称无条件解决 $abc$ 猜想或考拉兹猜想；对标准 $T_1$ 的**无条件奇数密度与全 $\mathbb{N}$ 密度增量均为 `0`**。
4. 仅含源代码、文档、论文 PDF 与经核验 JSON 结果，不含预编译二进制。

---

## 2. 独立复现与核验命令

```bash
sha256sum -c SHA256SUMS.txt

cd lean
lake exe cache get        # optional: download prebuilt Mathlib oleans
lake build                # standalone ~7185 jobs (full repo: 7740 jobs)
lake env lean verify_route_a_axioms.lean

cd ../scripts
python3 route_a4_v2_check.py   # expected: cycles=180 max_m=25 v2_violations=0 verified=1

cd ../paper
tectonic route_a_abc_collatz.tex
```

---

## 3. 核验指标摘要

| 项目 | 指标 |
| :--- | :--- |
| Lean 4 构建 | 全仓 `7740 jobs` / 独立 Route A 子集 `7185 jobs`，0 errors, 0 warnings |
| Route A 模块 | 4 个 `.lean` 文件，`3,835` 行，`max_len ≤ 100`，零禁词 |
| 公开定理/引理 | **`84` 条**（`#print axioms` 全部严格为 `[propext, Classical.choice, Quot.sound]` 子集） |
| 数值核验 | 三套 C++17 累计 $3 \times 10^8$ 正奇数（`0` 溢出/`0` 违例）+ `route_a4_v2_check.py`（180 环 `v2_violations=0`） |
| 论文成品 | **`9` 页 PDF（`144.70 KiB`）**，14 篇参考文献，Tectonic `LOG_COMPLETELY_CLEAN` |
| 无条件密度增量 | 奇数密度 = `0`，全 $\mathbb{N}$ 密度 = `0` |
