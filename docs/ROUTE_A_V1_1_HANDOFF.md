# 路线 A 收官交接单（`v1.1.0`：全尺寸无真零子集和无条件证明）

**日期**：2026-12-24  
**定位**：路线 A 的**最后一轮高性价比封箱升级（`v1.1.0`）**。完成后即可正式封箱路线 A，全面转战路线 B。

---

## 1. 当前基线与本轮唯一目标

- **当前已发布基线**：
  - GitHub 仓库：[`aaddbda/collatz-abc-cycles-lean`](https://github.com/aaddbda/collatz-abc-cycles-lean)（Release [`v1.0.1`](https://github.com/aaddbda/collatz-abc-cycles-lean/releases/tag/v1.0.1)，Commit [`c5eadfc6`](https://github.com/aaddbda/collatz-abc-cycles-lean/commit/c5eadfc6cfe2ea2a8ac7b5f1066d4c141c9a8a4a)，CI `Verification` **success**）
  - Zenodo Concept DOI：[`10.5281/zenodo.25600861`](https://doi.org/10.5281/zenodo.25600861)（`v1.0.1` Version DOI：[`10.5281/zenodo.25600862`](https://doi.org/10.5281/zenodo.25600862)）
  - 规模与状态：4 个 Lean 4.36.0 模块、**77 条**公开定理/引理（0 `sorry` / 0 `native_decide` / 0 自定义 `axiom`）、9 页 Tectonic 零警告 PDF（[route_a_abc_collatz.pdf](file:///home/canary/antigravity/paper_route_a/route_a_abc_collatz.pdf)）
- **本轮唯一目标**：
  在 [CollatzLab/MCycleSubsumStructure.lean](file:///home/canary/antigravity/CollatzLab/MCycleSubsumStructure.lean) 中，将现有的 2 项排除定理 `genMCycleTuple_no_two_term_subsum`（$|S| = 2$）无条件升级为**全尺寸无真零子集和定理** `genMCycleTuple_no_proper_vanishing_subsum`（对所有 $m \ge 1$、所有奇数 $d \ge 1$、所有非空真子集 $1 \le |S| \le 2m+1$ 成立），顺带给出 $m = 1$ 的 4 项特化推论；同步更新论文与投稿单，打包 `v1.1.0` 审校包，随后封箱。

---

## 2. 明确不做的事（Anti-Scope）

- **不要**花轮次尝试排除 4 项平面 $1 < c \le 2$ 的高次例外曲线集 `E_hi`（3 项 `EffectiveABC` 经 2-adic `q`-约化已给出更强、完全无例外集且无 Baker 的 1-circuit 界，且上游 `MinimalFourTermException` 对 `E_hi` 仅给存在性而非显式多项式）。
- **不要**尝试用 Family 383 突破 $m \to \infty$ 或发散轨道（维数随 $m$ 增长，例外超曲面与常数失去一致性，发散轨道无闭合 $S$-单位零和）。
- **不要**修改 `/home/canary/Documents/Codex/` 下任何文件。
- **保持改动外科手术级**：除非编译确实必需，不要改动 `CollatzLab/GenCollatzCycle.lean`、`CollatzLab/EffectiveABCCycle.lean` 或 `CollatzLab/FourTermExceptionCycle.lean`。

---

## 3. 完整数学证明与 Lean 4 形式化蓝图

全部新增代码建议直接落在 [CollatzLab/MCycleSubsumStructure.lean](file:///home/canary/antigravity/CollatzLab/MCycleSubsumStructure.lean) 中，复用已有的 `genMCycleB_add_block_le`（约第 309 行）、`genMCycleTuple_sum_zero`、`hc.hd_odd`、`hc.hr`、`hc.hs` 与 `hc.odd_steps`。

### 定义：显式 2-adic 赋值函数 `genMCycleV2`

```lean
def genMCycleV2 {m : ℕ} (r s : Fin m → ℕ) (i : Fin (2 * m + 2)) : ℕ :=
  if i.val = 0 then
    mCycleLen r s
  else if i.val = 1 then
    0
  else if h1 : i.val < 2 + m then
    genMCycleB r s ⟨i.val - 2, by omega⟩
  else
    genMCycleB r s ⟨i.val - 2 - m, by omega⟩ + r ⟨i.val - 2 - m, by omega⟩
```

### 引理 1：精确 2-adic 整除性

对任意 `i : Fin (2 * m + 2)`，令 `v := genMCycleV2 r s i`、`a := genMCycleTuple d m hc.hm x r s`，证明：

- `(2 ^ v : ℤ) ∣ a i`
- `¬ ((2 ^ (v + 1) : ℤ) ∣ a i)`

**提示**：
- 利用 `hc.hd_odd`（`d % 2 = 1`）、`hc.odd_steps ⟨0, hc.hm⟩ 0 (hc.hr _)`（`x ⟨0, hc.hm⟩ % 2 = 1`）与 `3 ^ k % 2 = 1`；
- 对每个分支把 `|a i|` 写成 `2 ^ v * oddPart`（`oddPart % 2 = 1`），即可一口气得到整除与不可被 `2 ^ (v + 1)` 整除。

### 引理 2：除 `{1, 2}` 外赋值严格两两互异

因为 `r j ≥ 1`（`hc.hr`）、`s j ≥ 1`（`hc.hs`），有严格链：
$$
0 = B_0 < B_0 + r_0 < B_1 < B_1 + r_1 < \dots < B_{m-1} < B_{m-1} + r_{m-1} < L.
$$

用 `genMCycleB_add_block_le` 与 `j < j'` 时的 `B_j + r_j + s_j ≤ B_{j'}` 证明：

1. `genMCycleV2 r s i = 0 ↔ i.val = 1 ∨ i.val = 2`
2. 对任意 `i j : Fin (2 * m + 2)`，若 `i ≠ j` 且 `genMCycleV2 r s i = genMCycleV2 r s j`，则 `(i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)`；
3. 推论：对任意不同时包含 `⟨1, by omega⟩` 与 `⟨2, by omega⟩` 的有限集 `S : Finset (Fin (2 * m + 2))`，`Set.InjOn (genMCycleV2 r s) (S : Set _)`。

### 引理 3：单射 2-adic 赋值非空子集和必非零

设 `S : Finset (Fin (2 * m + 2))` 非空，且 `genMCycleV2 r s` 在 `S` 上单射，则：

```lean
∑ i ∈ S, genMCycleTuple d m hc.hm x r s i ≠ 0
```

**证明**：
- 取 `v* := (S.image (genMCycleV2 r s)).min' (hne.image _)`，并取 `i* ∈ S` 使得 `genMCycleV2 r s i* = v*`；
- 对所有 `i ∈ S.erase i*`，由最小性与 `S` 上单射得 `v* + 1 ≤ genMCycleV2 r s i`，从而由引理 1 得 `(2 ^ (v* + 1) : ℤ) ∣ a i`，进而在 `S.erase i*` 上求和仍被 `2 ^ (v* + 1)` 整除；
- 若 `∑ i ∈ S, a i = 0`，则由 `Finset.add_sum_erase` 得 `a i* = - ∑ i ∈ S.erase i*, a i`，故 `(2 ^ (v* + 1) : ℤ) ∣ a i*`，与引理 1 矛盾。

### 主定理：`genMCycleTuple_no_proper_vanishing_subsum`

```lean
theorem genMCycleTuple_no_proper_vanishing_subsum {d m : ℕ} {x r s : Fin m → ℕ}
    (hc : IsGenMCycle d m x r s)
    (S : Finset (Fin (2 * m + 2))) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∑ i ∈ S, genMCycleTuple d m hc.hm x r s i ≠ 0
```

**证明**：
- 令 `Sᶜ := Finset.univ \ S`，由 `hproper` 知 `Sᶜ.Nonempty`；
- 由 `genMCycleTuple_sum_zero` 得 `∑ i ∈ S, a i + ∑ i ∈ Sᶜ, a i = 0`，故 `∑ i ∈ S, a i = 0 → ∑ i ∈ Sᶜ, a i = 0`；
- 令 `i1 := ⟨1, by omega⟩`、`i2 := ⟨2, by omega⟩`：
  - 若 `¬ (i1 ∈ S ∧ i2 ∈ S)`，直接对 `S` 应用引理 3；
  - 若 `i1 ∈ S ∧ i2 ∈ S`，则 `i1 ∉ Sᶜ ∧ i2 ∉ Sᶜ`，对 `Sᶜ` 应用引理 3。

### 附加推论：`genOneCircuitTuple_no_proper_vanishing_subsum`

特化至 `m = 1`（`Fin 4`），直接无条件给出 1-circuit 的全部 **14 个**非空真子集和均非零（覆盖并强于仅 3 条二项线 $\mathcal{L}_1$）：

```lean
theorem genOneCircuitTuple_no_proper_vanishing_subsum {d x n b : ℕ}
    (hc : IsGenOneCircuit d x n b)
    (S : Finset (Fin 4)) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∑ i ∈ S, genOneCircuitTuple d x n b i ≠ 0
```

*(注：检查 `genOneCircuitTuple` 四个坐标的顺序与 `m = 1` 时 `genMCycleTuple` 完全一致，必要时用 `rfl` / `fin_cases` 对齐。)*

---

## 4. 数值复核（轻量，`< 1 秒`）

Round 43 的 C++17 测试（累计 $3 \times 10^8$ 正奇数，172 个 $m \le 11$ 周期环，0 个真零子集和）已完全覆盖该定理的经验检验。**无需重跑大规模计算**；可选地在 `scripts/` 下跑一个 `< 1s` 的检查确认这 172 个环的 `v2` 分布恰好仅 `{1, 2}` 取值 `0`、其余 $2m$ 项严格递增。

---

## 5. 论文、审校包与发布同步（`v1.1.0`）

1. 更新 [paper_route_a/route_a_abc_collatz.tex](file:///home/canary/antigravity/paper_route_a/route_a_abc_collatz.tex)：
   - 将原 Theorem `thm:no-two-term` 升级为全尺寸无条件定理（覆盖全部 $1 \le |S| \le 2m+1$，并保留原 2 项推论说明其已成为特例）；
   - 同步更新摘要、Section 1 / 5 / 6（尤其是 Stage 3 Outlook 中“非退化前提已完全无条件证毕”这一强结论）、Table 3 与公开定理总数（`77` → 新计数）；
   - 保留现有 Zenodo Concept DOI `10.5281/zenodo.25600861` 引用（不硬编码旧 Version DOI 为最新版，或明确标明更新至 `v1.1.0`）。
2. 更新 [paper_route_a/ARXIV_CHECKLIST.md](file:///home/canary/antigravity/paper_route_a/ARXIV_CHECKLIST.md) 与 `RESEARCH_ROADMAP.md`。
3. 打包审校包 `route_a_v1_1_review_bundle.zip`（含更新后的 `MCycleSubsumStructure.lean`、全部 4 个 `.lean` 文件、新编译 `route_a_abc_collatz.pdf` / `.tex`、全量 `#print axioms` 日志与 `SHA256SUMS.txt`）交回主 Agent 复核。
4. 复核通过后发布 GitHub Release `v1.1.0`，Zenodo 会在 Concept DOI `10.5281/zenodo.25600861` 下自动归档新版本 DOI，**路线 A 正式封箱**。

---

## 6. 强制验收门槛

1. `lake build` 返回码 `0`，零错误、零警告、零 `sorry`、零 `native_decide`。
2. 对全部 4 个 Route A 模块的所有公开定理/引理运行 `#print axioms`，结果**严格为 `[propext, Classical.choice, Quot.sound]` 的子集**。
3. `tectonic --keep-logs route_a_abc_collatz.tex` 零错误、零警告、零 Overfull / Underfull `\hbox`（核查完删除 `.log`）。
4. 确认未改动 `/home/canary/Documents/Codex/` 下任何文件，并附清晰 `SHA256SUMS.txt`。
