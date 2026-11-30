# 中央奇数窗 cut 任务 1a9440c0 的输入缺口

本篇记录对任务 `L-goldbach-cut-1a9440c032dad8895d89bc0e` 的核对结论：命题的数值行为、
本地可用输入模块、以及为什么现有已核验模块顶不上缺口。目的是让下一轮不必重复数值探索。

## 1. 任务形态

- 命题是**裸命题**：没有子命题假设 binder，只有一个 `∃ δ > 0, ∃ x3, ∀ x4 ≥ x3` 的结论。
- 取 `N = 2^x4`，窗口 `x7 = {x7 ∈ Finset.range (N+1) | N ≤ 3·x7 ∧ 3·x7 ≤ 2N ∧ x7 % 2 = 1}`，
  结论为 `(-2/3 + δ)·N ≤ ∑_{x8 ∈ x7} (w(x8) - 2)·(w(N - x8) - 2)`，
  其中 `w(p) = if p.Prime then log p else 0`。

## 2. 数值行为（实测）

用素性判定直接求和，窗口为 `N ≤ 3x ≤ 2N` 的奇数 `x`：

| `k` | `N = 2^k` | `|窗口|` | `T/N` | `A/N` | `S/N` | 相对 `-2/3` 的余量 |
| --- | --- | --- | --- | --- | --- | --- |
| 12 | 4096 | 683 | −0.2786 | 0.3945 | 0.6731 | 0.3880 |
| 16 | 65536 | 10923 | −0.2075 | 0.4566 | 0.6640 | 0.4592 |
| 20 | 1048576 | 174763 | −0.2243 | 0.4399 | 0.6642 | 0.4424 |
| 22 | 4194304 | 699051 | −0.2273 | 0.4383 | 0.6656 | 0.4394 |

其中 `T = ∑ (w(x)-2)(w(N-x)-2)`、`A = ∑ w(x)w(N-x)`、`S = ∑ (2w(x)+2w(N-x)-4)`。
**口径订正**：设 `W = ∑ w(x)`、`I` 为窗口集合，则由反射 `∑w(N-x) = W` 得
`S = 4W - 4|I|`，而 `T = A - 4W + 4|I|`，故恒等式是 **`T = A - S`**（不是 `T = A - 4S + 4|I|`）。
上一版把 `S` 的定义换成了 `W` 却保留了 `4S` 的系数，按那个口径算常数会差一个 4 倍因子。

结论：命题在数值上成立，且余量稳定在约 `0.44·N`，远宽于阈值 `2/3`。`T/N` 在 `k ≥ 16` 后
收敛到约 `−0.22`，说明这是渐近稳定的真命题，不是开放前沿。

本轮另做了一次独立复算（自建筛法，`k = 12,16,20,22`）：`A/N` 依次为 0.3945、0.4566、
0.4399、0.4383；中央窗内两端皆素的素数对个数依次为 28、278、2668、8702，且
`pairs·log²(N/3)/N` 稳定在 0.356、0.424、0.415、0.415。即 `A ≈ 0.44·N` 主要由
`约 0.41·N/log²N` 个素数对乘 `log²(N/3)` 贡献，与 Hardy–Littlewood 量级一致。

## 3. 结构分解（实测）

把窗口按「两端皆素 / 恰一端素 / 两端皆合」分类后（`x` 与 `N-x` 各计一次）：

- 两端皆素：正贡献，主项 `≈ (1/4)·N/log²N` 量级；
- 恰一端素：**唯一的主负项**，单侧 `≈ −0.42…−0.51·N`；
- 两端皆合：正贡献 `≈ +0.47·N`。

正负几乎精确抵消，差额落在 `−0.22·N`。这说明该命题无法靠粗估取胜，必须把三类分开控制。

## 4. 缺口：需要的是常数级下界，不是 `x²` 级

命题要证的是 `T ≥ (-2/3 + δ)·N`，即需要中央窗内**素数对计数或对数质量**的**常数级**下界
（形如 `A ≥ c·N`）。上一轮的误判是以为需要 `≳ N/log²N` 型的强下界——数值上
`A/N ≈ 0.44` 远大于 `N/log²N`，但真正卡住的是「两端皆素」这一类的**下界**能否与
「恰一端素」的**上界**配平。

本地已核验模块 `Conjectures.Goldbach.CentralFirstMoment`
（`lean/Conjectures/Goldbach/CentralFirstMoment.lean`，6.8 KB）给出的形式是：

```
∃ c > 0, ∃ X, ∀ x ≥ X, c·x² ≤ ∑_{n ∈ [x,2x] 且 n 为偶数} C n
```

其中 `C n = ∑_{p : n ≤ 3p, 3p ≤ 2n} w(p)·w(n-p)`。

两点不匹配：

1. **量级**：`c·x²` 是 `x²` 级，在 `x = N/2` 处给 `A ≥ N²/256`，即 `A/N ≥ N/256`，
   随 `N` 增长，不是常数级下界。用它无法定出任何常数 `δ`。
2. **求和域**：`CentralFirstMoment` 求和遍及**偶数块** `[x, 2x]` 的全部 `n`，而目标是**单点** `n = N`
   的中央窗且限制 `x` 为奇数。偶数块是求和、目标是单点，两者不能直接互推。

结论：块级 `x²` 下界无法导出单点常数级下界，本任务缺的是**单点中央窗素数对的常数级下界**。

## 5. 依赖链的权威核对（本轮完成）

上一轮只在本仓库内 grep，结论「顶不上缺口」只覆盖了本地。本轮改到**线上权威源头**核对：

- 线上 `https://www.goldbach.tech/verified-imports.json`（5944 个已验证模块 → SHA256 字典）。
- 线上 `python tools/goldbach.py catalogue-status`（4871 个 gap 的 `proved` 标记 + 446 条 desk 分配）。

核对结果，本任务的真实依赖链是：

| 环节 | 载体 | 状态 |
| --- | --- | --- |
| 代数拆分 `T = A - S` | 父 cut `Cut8c9adfb40dff769b5de92d28` 的 `key` 恒等式 | 已证 |
| Premise 2/2：`S ≤ (19/24)·N` | `Conjectures.Cuts.Task3b5d730214cde39610e5bf3f` | 台账 `proved: true` |
| 权重几何：`log p·log(n-p) ≥ (log n)²/4` | `Conjectures.Cuts.Taskad0851702797dad16ccbb0f5` | 台账 `proved: true` |
| 桥接：合成 `A ≥ (c₁/4)·N` | `Conjectures.Cuts.Cut04bb08500e479ae733f19637` | 受信名单有 SHA256 |
| **计数前提：`c₁·N/(log N)² ≤ #{中央窗素数对}`** | `L-goldbach-dyadic-central-prime-mass` | **开放，另有独立 `working` 租约（他人办理）** |

`Cut04bb08500e479ae733f19637` 的 child-2 就是「权重几何」，child-1 就是「计数前提」；它的
child-2 已由 `Taskad0851702797dad16ccbb0f5` 证毕。因此 `Cut04bb08500e479ae733f19637` 可直接
import，只剩 child-1 未证。

### 本轮已完成的 Lean 侧工作

`lean/Conjectures/Cuts/Task1a9440c032dad8895d89bc0e.lean` 里（分支上三个提交）：

- 代数口径订正为 `T = A - S`（新增 `one_sided_correction`、`centered_sum_eq_pair_minus_correction`）；
- `import Conjectures.Cuts.Task3b5d730214cde39610e5bf3f`，把已证的单边软估计 `S ≤ (19/24)·N` 接进来；
- 新增组装定理 `Conjectures.Cuts.Task1a9440c032dad8895d89bc0e_aux.assembly`：给定
  `∀ k ≥ k₀, c·2^k ≤ ∑_{p∈窗} w p·w (2^k - p)`，即得冻结结论，取 `δ = c - 1/8`。
  **所需常数是 `c > 1/8`。**
- 新增精确权重几何 `weight_geom_exact`：`log p·log(N-p) ≥ log²(N/3)`，
  强于已证的 `Taskad0851702797dad16ccbb0f5`（后者只给 `(log N)²/4`）；
- 新增加强版桥接 `pair_mass_from_count`：计数前提
  `c₁·N/log²N ≤ #{中央窗素数对}` ⟹ `A ≥ c₁·N·log²(N/3)/log²(N)`，
  而已验证的 `Cut04bb08500e479ae733f19637` 只能给 `A ≥ (c₁/4)·N`。

**公理依赖实测**：对五条辅助引理（`weight_geom_exact`、`pair_mass_from_count`、
`assembly`、`one_sided_correction`、`centered_sum_eq_pair_minus_correction`）
逐条 `#print axioms`，读数均为
`[propext, Classical.choice, Quot.sound]`——正是 `tools/check-lean.mjs` 的白名单，
且不含 `sorryAx`。整文件 `lake build` 退出码 0（18255 jobs，29 秒）。

于是目标精确化为：**中央窗素数对对数质量的常数级下界，常数大于 `1/8`。**

（订正：该常数门槛已被去除。PNT 精度的一侧界 `S ≤ (2/3+ε)·N` 证出后，素数对质量
只需任意正的 `c`，见 [[even-window-assembly-pnt]]。）

### 三条实测结论（对选路线有用）

1. **桥接模块的粗权重让计数路线在数值上走不通。** `Cut04bb08500e479ae733f19637` 用
   `log p·log(n-p) ≥ (log n)²/4`，实测（`k = 20/22/24`）给出 `A/N ≥ 0.1205`，
   恰好压在阈值 `1/8 = 0.125` 下方；换成精确权重 `log(N/3)²` 则 `A/N ≥ 0.415`。
   换算成计数常数：粗权重要求 `c₁ > 1/2`，而实测真值
   `c₁ = pairs·log²(N)/N` 依次为 0.4890、0.4825、0.4819（`k = 20/22/24`）——**永远达不到**；
   精确权重要求 `c₁ > 0.147`（`log²(N/3)/log²(N) ≈ 0.85…0.87`），余量 3.3 倍。
   这是站内此前无人指出的事实：那条看似现成的路是死的。
2. **「素数幂对」归约几乎没放宽难度。** `Cutf09c3910f27e7acb520f40b3` 把计数前提归约到
   「中央窗内素数幂对」计数，但因 `N = 2^k` 为偶数、`N-p` 为奇数，奇数素数幂绝大多数就是素数本身，
   实测素数幂对个数与素数对个数之比为 1.0004 / 1.0006 / 1.0036（`k = 20/22/16`）。
   该归约只多出 1–5 个对，不构成实质降低。
3. **「同窗粗半素数上界」是缺口旁边的平行入口。** 题库 `L-goldbach-central-rough-chen-mass`
   （轨道 `farey-inverse-sieve`）给 Chen 型计数 `1.98·C₀·D·N/log²N`，其 brief 明说
   「若再把同窗粗半素数的上界压到 1.98 以下，两界相减即得真正的双素数表示」。
   站内核对：**没有任何模块给出这个上界**。若它被证出，配合上面的精确权重几何，
   可直接产出本任务所需的素数对下界。

### 端到端连接：已尝试并回退

把 `pair_mass_from_count` 与 `assembly` 接成一条「计数前提 ⟹ 冻结结论」的定理时，
卡在 filter 谓词的合取投影上（四项合取左结合，`.2.1.1` 才到目标层），
迭代约八轮未打通，判断该连接处没有新增数学（全是 set 形状体操），
已从文件中回退，保留两条引理作并列交付。**下一轮若要接通，应直接复用
`Cut04bb08500e479ae733f19637` 已验证模块的现成结构，而不是重写 filter 体操。**

### `S ≤ (2/3+ε)·N`（已证）

已证的软界是 `S ≤ (19/24)·N ≈ 0.7917`，而实测 `S/N ≈ 0.664`——缝隙 `1/8` 恰好等于
阈值本身，这就是为什么必须 `c > 1/8`。若能证

```
∀ ε > 0, ∃ K, ∀ k ≥ K:  S ≤ (2/3 + ε)·N
```

则开放目标 `∃ c > 0` 的**任意**常数都直接够用（取 `ε = c/2` 得 `δ = c/2`），
本任务与那条开放线之间的常数匹配问题整个消失。

（此路已走通：定理与自包含交接见 [[one-sided-pnt-bound-handoff]]，接线与新装配见
[[even-window-assembly-pnt]]。）

可行性已核实：解析侧用 Mathlib 现成的 `Chebyshev.theta_eq_sum_Icc` 与
`Chebyshev.tendsto_theta_div_atTop`（`θ(x)/x → 1`）即可；难点在**窗口奇数计数**
`|I| ≥ N/6 − O(1)` 这个纯算术步骤——截断除法 `N/3` 与奇偶性需在 Lean 里对平。
站内无此方向的开放题（frontier 快照 118 条开放候选中无对应条目），可作为独立贡献发布。

### 缺口的准确定位

`L-goldbach-dyadic-central-prime-mass`（`research/gaps.json` 的 `gaps[383]`，轨道
`odd-character-interference`，`program: correlation`，`role: target`）的冻结声明是：

```
∃ c > 0, ∃ k₀, ∀ k ≥ k₀, c·(2^k) ≤ ∑ p ∈ (range (n+1)).filter (n ≤ 3p ∧ 3p ≤ 2n), w p · w (n-p)
```

这正是 child-1 的对数质量版本。`research/ROADMAP.md` 在该轨道上写明现状为「二幂子族还缺
非实特征及**逐个中心窗的正质量**」，即本轨道自己标注的未攻克解析目标。
`lean/Conjectures/Goldbach/DyadicCentralPrimeMass.lean` 尚未建立（纯目标声明）。
台账 446 条 desk 分配里，`L-goldbach-dyadic-central-prime-mass` 有**独立的 `working`
租约**（他人办理），不是本任务的 lease；本任务的 lease 是 `1a9440c0` 自身。

另一处核对：`L-goldbach-central-rough-chen-mass`（轨道 `farey-inverse-sieve`）也有独立
`working` 租约，其 brief 指向的「同窗粗半素数上界」站内同样无人提供。

结论：本任务不是「证明没写完」，而是**上游一个真正的开放目标**。本仓库已有的
`FareyInitialSieveLower` / `CentralSieveUpper` / `DyadicCellShortPrimeFloor` /
`BeaumontCentralGapDensity` 四个候选模块本轮已逐一核对签名：前者给的是筛后集合的**下界**
（`V n z - V n (√n)/8 ≤ S n z`），中者给的是素数对**计数上界**，都与「单点中央窗素数对
常数级下界」不同向。`CentralBlockPrimeInput` 给的是**单边**质量下界 `∑_{p∈P x} w p ≥ x/12`，
`CentralBlockMomentTransfer` 给的是**块级**转移 `(∑_{p∈P x} w p)² ≤ ∑_{n∈I x} C n`，
二者都无点态常数下界。

## 6. 环境状态

- 本地 Lean `v4.36.0`（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）与 Mathlib
  `fc4f59e5` 依赖已就绪，`.lake` 缓存约 6.9 GB；实测编译
  `Conjectures/Cuts/Cut8c9adfb40dff769b5de92d28.lean` 退出码 0、耗时约 27 秒。
- `Conjectures` 库首次全量构建 18257 个 job，退出码 0；此后单文件 `lake env lean`
  检查约 20–30 秒。**跨模块 import 必须先 `lake build +<模块>`**，直接
  `lake env lean <文件>` 会报 `unknown module prefix 'Conjectures'`。
- 任务 lease 在手上（`goldbach.py status` 报 `state=working`、handle `gkd2323c`、零 strike），
  分支 `goldbach/L-goldbach-cut-1a9440c032dad8895d89bc0e/469d55aa` 已建。
  分支基线已 rebase 到 `origin/main`（`ce0fde88`），相对它只多两个文件：
  任务 Lean 文件与本笔记。
