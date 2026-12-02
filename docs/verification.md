# 验证记录

核验日期：2026-12-02。本记录区分本地证据与 GitHub CI。
GitHub 拒绝令牌写入工作流路径（403），所以本次发布尚未启用远程 CI。
工作流模板保存在 `docs/lean-ci.yml`，启用后以 PR 中的 checks 为准。

## 完整导出的双版本核验

同一份 `standalone/KPhiSmallOmega.lean` 分别放入两套 Mathlib 环境，
追加 `AxiomAudit.lean` 中的三个边界示例和五条核心结论的 `#print axioms` 命令，
运行 `lake env lean KPhiSmallOmegaBundleAudit.lean`。

| Lean | Mathlib 提交 | 退出码 |
| --- | --- | --- |
| 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | 0 |
| 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` | 0 |

这是对完整导出及其依赖的核验。没有声称整个模块化项目均在 4.33.1 下构建过。

核验文件 SHA-256（保留原始换行字节）：

```text
3D12FC7DB601CC481F6BEC01F60BA928E0278D57D70EC4AA064DCD831EE71E98
```

两套环境均报告：

```text
'LehmerK.totient_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LehmerK.k_totient_ne_of_small_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'LehmerK.totient_not_dvd_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'LehmerK.six_le_prime_factors_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'LehmerK.a037225_small_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 模块化发布包

发布包使用独立的 Lake 配置、默认构建目标 `LehmerResearch` 和锁定的依赖清单。
`AxiomAudit.lean` 列出了八个证明模块中的全部 44 条定理和引理。
运行 `python scripts/verify.py` 构建项目、核验边界、公理依赖和导出源码一致性。

独立发布目录内执行 `python scripts/verify.py`，默认目标构建成功，
三个边界示例通过，44 条声明全部通过公理白名单检查，进程退出码为 0。
导出源码与六个来源模块的一致性也已检查通过。

```text
Build completed successfully (18268 jobs).
PASS: 44 declarations; only Classical.choice, Quot.sound, propext allowed.
```

本地复用了已安装的 Mathlib 依赖缓存，八个证明模块及汇总入口在独立发布目录重新构建。
没有把依赖缓存或本地编译产物提交到仓库。CI 模板配置为从检出源码和获取依赖缓存开始独立构建。

## 检查范围

公理白名单仅有 `propext`、`Classical.choice`、`Quot.sound`。
检查器拒绝缺失的声明输出和额外公理；已用缺失输出、`sorryAx` 两种反例检查拒绝分支。
白名单检查覆盖所列声明的传递依赖。

边界示例检查 n=0、k=1 与素数情形。证明源码无 `sorry`、`admit` 或新增公理。
旧证明中仍有 `push_neg` 弃用、冗余 tactic、旧模块风格等警告；本记录不声称零警告。
本地编译、边界检查、公理检查不等于文献创新性评审，也不等于平台对其无界目标的验收。
