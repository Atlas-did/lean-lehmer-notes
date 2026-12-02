# Lean Lehmer Notes

Elementary Lean 4 formalizations of Lehmer-type bounds for `kφ(n) = n − 1`.

Two main results:

- for every `k ≥ 2` and positive `n` with `ω(n) ≤ 5`, `k * Nat.totient n ≠ n - 1`;
- every solution with `k ≥ 2` satisfies `ω(n) ≥ 7` (Lehmer's 1932 bound).

这是关于方程 **kφ(n) = n − 1** 的可复现形式化研究笔记。
这里的 ω(n) 指**不同素因子的个数**，在 Lean 中是 `n.primeFactors.card`。
ω ≥ 7 是 Lehmer (1932) 的经典界；文献中 Burcsi–Czirbusz–Farkas (2011) 汇报了计算得到的更强界 ω ≥ 15，本仓库不含其形式化。我们不声称新的数学下界，也没有解决 Lehmer 猜想。

## 已证明的范围

| 条件 | 结论 | Lean 声明 |
| --- | --- | --- |
| n > 0，k ≥ 2，ω(n) ≤ 5 | kφ(n) ≠ n − 1 | `LehmerK.k_totient_ne_of_small_omega` |
| n > 1，n 为合数，ω(n) ≤ 5 | φ(n) ∤ n − 1 | `LehmerK.totient_not_dvd_pred` |
| n > 0，k ≥ 2，kφ(n) = n − 1 | ω(n) ≥ 7 | `LehmerSeven.seven_le_omega` |
| n > 0，k ≥ 2，3 \| n，kφ(n) = n − 1 | k ≥ 4 | `LehmerObstructions.four_le_quotient_of_three_dvd` |
| n > 1，n 为合数，φ(n) ∣ n − 1 | ω(n) ≥ 7 | `LehmerA037225.omega_ge_seven_of_dvd` |
| m > 1，m ≡ 1 (mod 4)，2φ(m) = m − 1 | 无平方因子 ∧ 奇 ∧ ¬3∣m ∧ ω ≥ 7 | `LehmerA037225.h4_counterexample_constraints` |
| n > 0，2φ(n) = n − 1 | 2^(ω(n)+1) ∣ n − 1 | `LehmerA037225.pow_two_dvd_pred` |
| n > 0，2φ(n) = n − 1，ω(n) ≥ 7 | 256 ∣ n − 1 | `LehmerA037225.h4_mod_256` |
| n 为奇数，ω(n) ≤ 5 | 384n ≤ 1001φ(n) | `LehmerK.totient_lower_bound` |
| n > 2，k ≥ 2，kφ(n) = n − 1 | n 为奇数 | `odd_of_k_totient_eq` |
| n > 0，k ≥ 1，kφ(n) = n − 1 | n 无平方因子 | `squarefree_of_k_totient_eq` |

统一定理不要求预先假设 n 是奇数、无平方因子，也不要求调用者排列素因子。
此外保留了二、三、四、五素因子的具体证明，以及 A037225 的受限推论。

```lean
import LehmerResearch

example {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hω : n.primeFactors.card ≤ 5) : k * n.totient ≠ n - 1 :=
  LehmerK.k_totient_ne_of_small_omega hk hn hω
```

条件有实际意义：自然数减法下 n=0 满足 `2φ(0)=0−1`；k=1 时素数满足等式；
素数也满足 φ(n)∣n−1。因此不能随意删除正性、k≥2 或合数条件。

## 复现

安装 [elan](https://github.com/leanprover/elan)，并准备 Python 3。
在仓库根目录运行：

```sh
lake exe cache get
lake build
python scripts/verify.py --skip-build
```

也可运行 `python scripts/verify.py`，一次完成构建和公理检查。
Windows 上使用 `python`；若系统只提供 `python3`，请相应替换。
首次运行需要联网获取 Lean 和 Mathlib 缓存，并需要数 GB 磁盘空间。

主环境为 **Lean 4.36.0 / Mathlib v4.36.0**，依赖提交由 `lake-manifest.json` 锁定。
核验脚本构建默认目标，再检查 `AxiomAudit.lean` 中列出的每条定理和引理。
公理白名单为 `propext`、`Classical.choice`、`Quot.sound`；检查器遇到缺失输出、
额外公理或编译失败都会返回非零退出码。部分旧证明有 tactic 弃用或冗余警告。

GitHub CI 配置模板见 [docs/lean-ci.yml](docs/lean-ci.yml)。首次发布使用的令牌
无法写入工作流路径，GitHub 返回 403，因此远程 CI **尚未启用**。
有工作流写入权限的维护者可将模板放到 `.github/workflows/lean.yml` 后提交，
CI 将在 PR 中独立构建并检查公理。当前通过的是本地核验。

`standalone/KPhiSmallOmega.lean` 是仅导入 Mathlib 的完整导出，适合在另一套环境中复核：

```sh
lake env lean standalone/KPhiSmallOmega.lean
```

它包含统一主定理及其依赖，不包含 `KPhi.lean` 的独立分情况证明。
本地还在 Lean 4.33.1 / 对应 Mathlib 环境中核验了这份完整导出；
具体证据见 [验证记录](docs/verification.md)。

## 阅读顺序

1. [证明思路](docs/proof.md)：k=2 的有限分支、乘积界、任意 k 的升级。
2. `Lehmer2.lean` → `Lehmer3.lean` → `Lehmer4.lean` → `Lehmer5.lean`。
3. `LehmerSmallOmega.lean`：把排序后的具体素数结果封装为 ω≤5 的结论。
4. `KPhiSmallOmega.lean`：统一处理任意 k≥2，并推出整除形式。
5. `Structure.lean`、`KPhi.lean`：结构性质与任意 k 的二、三、四素因子证明。

## 与平台提交的关系

这是自己的研究仓库。当前结果为 A037225 提供了 **ω(2n+1)≤5 条件下**的结论。
Left to Solve 上相应无界题目没有这项条件，因此当前证明不能充当其完整解答。
编译通过验证的是这里明确写出的 Lean 命题，不代表平台已接受或计分。
后续若向平台提交，需要逐字核对目标、依赖、公理和对应版本，并通过平台 checker。

下一步可继续优化证明的可读性、对照文献和寻找适合上游复用的引理。
将 ω≤5 扩展到更大有限范围也只是加强必要条件，不会自动消除无界缺口。

## 来源与许可

数学背景：[Lehmer's totient problem](https://en.wikipedia.org/wiki/Lehmer%27s_totient_problem)、
[OEIS A037225](https://oeis.org/A037225)。这两个链接用于背景和题目定位，
不表示本仓库已逐条重现其中引用的所有文献或最强已知界。

证明使用 [Mathlib](https://github.com/leanprover-community/mathlib4) 的素性、欧拉函数、
素因子分解与算术 tactic API。本仓库内容按 [Apache-2.0](LICENSE) 发布；
依赖保留各自的许可与署名。
