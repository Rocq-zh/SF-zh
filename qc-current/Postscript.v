(** * Postscript: 后记 *)

(* ################################################################# *)
(** * 未来方向 *)

(** 我们对未来的发展方向有许多计划：
       - 为满足归纳关系的数据自动派生【生成器|Generator】与【缩减器|Shrinker】
       - Vellum2 测试
       - DeepSpec Web 服务器
       - 仅包含测试内容的【《软件基础》】版本？
*)

(* ################################################################# *)
(** * 推荐阅读

    本短期课程旨在作为使用 QuickChick 开展基于性质的【随机测试|Random Testing】
    的入门介绍。对于感兴趣的读者，我们另提供以下参考文献以供延伸阅读：

    - Koen Claessen 与 John Hughes 在 ICFP 2000 上发表的原始 QuickCheck 论文。
      {https://www.cs.tufts.edu/~nr/cs257/archive/john-hughes/quick.pdf}

    - 原始 QuickChick 论文，重点介绍用于证明 QuickChick 生成器正确性的框架。
      {https://hal.inria.fr/hal-01162898/document}

    - 一项使用 QuickCheck 测试信息流控制抽象机【非干扰性|Non-Interference】的
      案例研究。
      {https://arxiv.org/abs/1409.0393v2}

    - 该案例研究的代码托管于 GitHub 的 QuickChick 组织下
      （{https://github.com/QuickChick}），同时提供 Haskell（「Testing
      Noninterference」）与 Coq（「IFC」）两个版本。

    - 一篇关于为一大类归纳关系派生 QuickChick 生成器的论文。
      {https://lemonidas.github.io/pdf/GeneratingGoodGenerators.pdf}

    - Leo 的博士学位论文。
      {https://lemonidas.github.io/pdf/Leo-PhD-Thesis.pdf}
 *)

(* 2026-12-11 18:12 *)
