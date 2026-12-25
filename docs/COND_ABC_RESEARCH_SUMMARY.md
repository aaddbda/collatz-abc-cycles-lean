# Conditional ABC (`CollatzLab/ConditionalABC/`) 研究成果总览

> **时间**：2026-12-24（覆盖 Round 50 `COND-ABC-1` + Round 51 `COND-ABC-2`）
> **工具链**：本地预编译缓存 `leanprover/lean4:v4.36.0`（Mathlib `v4.36.0`）；接口逐字对齐 `openai/math` Family 383（上游工具链 `leanprover/lean4:v4.34.1`）
> **工程红线验收**：`11` 个模块、`4,388` 行、`gt100=0`、`bad_toks=[]`、`lake build` **`8318 jobs` 零错误零警告**、`#print axioms` **`104/104`（`bare=104, attr=0`）`NON_STANDARD=[]`**（严格仅依赖 `[propext, Classical.choice, Quot.sound]`）。

---

## 一、学术诚实与范围边界

1. **Upstream Peer-Review Status**：截至 2026-12-24，`openai/math` Family 383（`EffectiveABC.lean`、`SharpHigherABC.lean`、`MinimalFourTermException.lean`、`EffectiveVojta.lean`）已在 Lean 4 中完成零 `sorry` 机器编译，但**仍待人类数学界完整传统同行评议**。因此本工程**严禁**使用自定义 `axiom`，也**严禁**宣称 `abc` 猜想或 Collatz 猜想已无条件获证。
2. **Two-Way Robustness（单行 `import` 可插拔架构）**：全部条件前提以纯 `Prop` `structure`（`EffectiveABCInterface`、`ParamABCInterface`、`SharpHigherABCInterface`、`ParamHigherABCInterface`、`FourTermExceptionInterface`）显式传入。一旦 Family 383 通过同行评议，仅需在 [Plugs/UnconditionalBridge.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Plugs/UnconditionalBridge.lean) 取消注释单行 `import` 即可零改动升级为无条件定理；即便上游局部需修订，本工作仍是 100% 独立严谨的条件归约与纯内核认证成果。
3. **Unconditional Density & Unbounded-`m` Boundary**：
   - 无条件正向 Collatz 奇数停时密度增量 = **`0`**；全自然数 $\mathbb{N}$ 停时密度增量 = **`0`**。
   - 所有高维 `SharpHigherABC` 周期长度界仅适用于**固定波谷数 $m$** 的周期环，**不适用**于 $m = \Theta(N)$ 的无界波谷环或发散前向轨道。

---

## 二、11 模块 Lean 4 清单与核心定理

| 模块 | 行数 | 核心定理 / 定义 |
| :--- | ---: | :--- |
| [Interfaces/Family383.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Interfaces/Family383.lean) | 239 | 逐字对齐 Family 383 的纯 `Prop` 接口与四层指数塔 `eta`/`wittLength`/`digitCount`/`heightThreshold`/`cutoff`；`ℚ` 特化引理 `charge_rat_rat`、`cost_rat`、`ratioField_finrank_rat`、`SharpHigherABCInterface.toParamRat` |
| [Core/CycleEquation.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Core/CycleEquation.lean) | 708 | 任意奇 $q \ge 3$、奇 $d \ge 1$、$\gcd(q,d)=1$ 的压缩映射 `qxCollatzT`、$(q-2)$ 仿射不变式、1-circuit 2-adic `u`-约化、`2^(n+b) < (1+d)q^n`、$(2m+2)$-项 `S`-单位零和元组 `qxMCycleTuple` 及 7 个纯内核回归见证 |
| [Core/RadicalBound.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Core/RadicalBound.lean) | 549 | `radical_pos`/`le_self`/`mul_le`/`pow_le`/`q_two_mul_le`；`qx_mcycle_coprime_x0_q`；质因子支集界；`vojtaRadical_qxMCycleTuple_le`；精确消去 $(q-2)$ 的 `tupleHeight_qxMCycleTuple_ge` |
| [Core/BakerInterface.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Core/BakerInterface.lean) | 218 | `BakerLog2qBound`；无 Baker 谷底界 `qx_mcycle_x_lt_two_pow`（$x_{\min} < m d 2^L$）与 Baker 多项式谷底界 `qx_mcycle_x_lt_baker_poly`（$x_{\min} < m d N^D / C_B$） |
| [Certs/LowRangeElim.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Certs/LowRangeElim.lean) | 434 | 纯内核 `by decide`（零 `native_decide`）低界 `x`-范围认证：`3x+1`（`x≤1000`）、`5x+1`（`x≤500`）、`3x+5`（`x≤500`） |
| [Certs/CongruenceSieve.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Certs/CongruenceSieve.lean) | 979 | **零缺口 `u`-约化 `n`-区间纯内核证书**（对**全部 $x \in \mathbb{N}$ 无界**）：`3x+1` ($n \le 1000$)、`5x+1` ($n \le 500$)、`3x+5` ($n \le 500$)；及**任意 $m \ge 1$ 模 `256` 2-adic 同余筛**：`3x+1` 排除 `86/128`（`67.19%`），`5x+1` 排除 `39/128`（`30.47%`） |
| [Theorems/OneCycle.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Theorems/OneCycle.lean) | 222 | `oneCycleMaxN`、`qx_one_circuit_bounds_of_param_abc`、`qx_one_circuit_bounds_of_effective_abc`（取 $\delta=1/q$，由 $q < 2^{q+1}$ 证分母恒正）、`collatz_one_circuit_bounds_of_{effective,param}_abc`、`naive_three_term_abc_vacuous` 负对照 |
| [Theorems/GenQxPlusD.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Theorems/GenQxPlusD.lean) | 113 | `5x+1`（$\delta=1/2$ 与 `EffectiveABC`）、`7x+1`、`3x+5` 条件显式界与已知真实环自洽检查 |
| [Theorems/MCycle.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Theorems/MCycle.lean) | 534 | 固定 $m$ 无 Baker（$0<\varepsilon<1$）与 Baker（全 $\varepsilon>0$）界、`SharpHigherABC` 泛型有限性；全 $m \ge 1$ 2-adic 估值唯一碰撞 `{1,2}` 与全部真非空子零和无条件非零；**$m=2$ 全 62 子零和排除、`m'=1` 退化归约与二分定理 `qx_two_cycle_branch_dichotomy`** |
| [Theorems/CombinedBound.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Theorems/CombinedBound.lean) | 258 | 双层拼接与**零缺口完备分类定理（对全部 $x \in \mathbb{N}$）**：`collatz_no_nontrivial_one_circuit_complete` ($C \le 10^{200}$)、`five_x_plus_one_exact_one_circuits_complete` ($C \le 10^{45}$)、`three_x_plus_five_exact_one_circuits_complete` ($C \le 10^{100}$) |
| [Plugs/UnconditionalBridge.lean](file:///home/canary/antigravity/CollatzLab/ConditionalABC/Plugs/UnconditionalBridge.lean) | 134 | `upgradeOneCycle`、`upgradeCombined3x1`、`upgradeCombined5x1`、`upgradeMCycle`、`upgradeComplete{3x1,5x1,3x5}`、`upgradeTwoCycleDichotomy` 及注释状态上游接入模板 |

---

## 三、核心数学结果摘要

1. **通用 $(q-2)$ 仿射不变式与高度消去**：
   对任意奇 $q \ge 3$、奇 $d \ge 1$、$\gcd(q,d)=1$，沿 $k$ 个连续奇步有
   $$2^k\bigl((q-2)T^{[k]}(x)+d\bigr) = q^k\bigl((q-2)x+d\bigr).$$
   对 $m$-cycle 的 $(2m+2)$-项 `S`-单位零和元组，利用 $\gcd(x_0,q)=1$ 与 $\gcd(a_0,a_2)\mid(q-2)d$，因子 $(q-2)$ 在射影高度下界中**精确抵消**：
   $$\operatorname{tupleHeight}(a) \ge L\log 2 + \log x_0 - \log d, \qquad \operatorname{vojtaRadical}(a) \le \log\bigl(2q(q-2)d\bigr) + \log x_0.$$
2. **通用 1-Circuit 无 Baker 无例外显式界**：
   结合 `u`-约化 $(2^{n+b}-q^n)u = d(2^b-1)$ 与 $2^{n+b} < (1+d)q^n$，对任意满足 $(1+\delta)\log 2 - \delta\log q > 0$ 的 $\delta>0$ 有
   $$n < \frac{\log C + (1+\delta)\log(2qd) + \delta\log(1+d)}{(1+\delta)\log 2 - \delta\log q}, \qquad x < dq^n.$$
   取 $\delta=1/q$ 时分母恒正（等价于 $q < 2^{q+1}$）。
3. **零缺口完备分类（对全部 $x\in\mathbb{N}$ 无上界缺口）**：
   借助结构递归 `fastPowAux` 与粗细两步 `advanceLCoarse`/`advanceL` 实现的纯内核 `u`-约化检查器，联合 `ParamABCInterface (1/2) C` 给出：
   - $3x+1$（$C \le 10^{200}$）：唯一 1-circuit 为 $(x,n,b)=(1,1,1)$；
   - $5x+1$（$C \le 10^{45}$）：唯一 1-circuits 为 $(1,2,3)$ 与 $(13,3,4)$；
   - $3x+5$（$C \le 10^{100}$）：唯一 1-circuits 为 $(1,1,2)$、$(5,1,1)$ 与 $(19,3,2)$。
4. **任意 $m \ge 1$ 模 `256` 2-adic 同余筛**：
   - $3x+1$：排除 **`86/128`（`67.19%`）** 奇剩余类，$x_0 > 1$ 仅剩 `42` 类；
   - $5x+1$：排除 **`39/128`（`30.47%`）** 奇剩余类，$x_0 \notin \{1,13\}$ 仅剩 `89` 类。
5. **全 $m \ge 1$ 真非空子零和排除与 $m=2$ 二分定理**：
   `qxMCycleV2` 在全部 $2m+2$ 项上仅于 $\{1,2\}$ 发生唯一 2-adic 估值碰撞（$v_2=0$），由此通过补集论证排除**所有** $1\le |S|\le 2m+1$ 的真非空子零和（$m=2$ 覆盖全部 62 个子集）。对 $m=2$ 给出 $x_0=x_1$（退化至 $m'=1$ 无例外 3 项 `abc` 界）与 $x_0<x_1$（真 2-cycle，62 子零和无条件非零 + `ParamHigherABCInterface 5` 例外/上界二分）。

---

## 四、多层次数值验证台账

| 验证套件 | 硬件 / 工具 | 样本量 | 耗时 | 溢出 / 违例 | 状态 |
| :--- | :--- | ---: | ---: | ---: | :--- |
| [cond_abc_qx_verify.cpp](file:///home/canary/antigravity/scripts/cond_abc_qx_verify.cpp) | CPU C++17 多线程 | `100,000,000` 奇数（`3x+1` `5e7`, `3x+5` `2.5e7`, `5x+1` `2.5e7`）+ `10/10` 回归锚点 + `7x+1` 扫至 `10^5` | `< 1 s` | `0 / 0` | `verified=true` |
| [cond_abc_lowrange_check.py](file:///home/canary/antigravity/scripts/cond_abc_lowrange_check.py) | Python 任意精度 | Steiner 穷举（`n ≤ 500`）交叉验证 | `< 1 s` | `0` 额外解 | 全部一致 |
| [cond_abc_gpu_scan_1e10.hip](file:///home/canary/antigravity/scripts/cond_abc_gpu_scan_1e10.hip) + [postverify](file:///home/canary/antigravity/scripts/cond_abc_gpu_postverify.py) | AMD RX 7900 XT (`gfx1100`) 精确设备端 `u128` + Python 后验 | **`15,000,000,000`** 奇数（`3x+1`, `3x+5`, `5x+1` 各 `[1, 10^10]` 全量 `5×10^9` 奇数）+ CPU `10^7` 交叉校验 | **`1.566 s`** | `gpu_ovf=0`, `unresolved=0` | **`POST_VERIFIED=true`** |

命中汇总（$x_0 \le 10^{10}$，1-circuit 与 2-cycle 全量）：
- `3x+1`：`(1, 1)`
- `3x+5`：`(1, 1)`, `(1, 5)`, `(1, 19)`, `(2, 23)`
- `5x+1`：`(1, 1)`, `(1, 13)`, `(2, 17)`
