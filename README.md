# Lean Lehmer Notes

关于 Lehmer 欧拉函数问题的小素因子情形的 Lean 4 形式化研究。

首次发布的源码、证明说明、依赖锁定与核验脚本将在 [publish-small-omega 分支](https://github.com/Atlas-did/lean-lehmer-notes/tree/publish-small-omega) 中审阅，再合入主分支。

核心结果：任意自然数 k≥2，正整数 n 若满足 ω(n)≤5，则 kφ(n)≠n−1。这里 ω 指不同素因子的个数。

这是已知必要条件的形式化，不是 Lehmer 猜想或平台无界题目的完整解答。
