(** * Preface: 前言 *)

(** 本卷【《软件基础》】介绍 QuickChick，它是面向 Rocq 的
    【基于性质的随机测试|Property-Based Random Testing】工具。 *)

(* ################################################################# *)
(** * 环境配置 *)

(** 学习本卷材料需要安装 QuickChick。本版教材要求 QuickChick 2.2 或更高版本，
    只需运行以下命令即可安装：

    [ opam install coq-quickchick ]

    若已安装旧版本，可通过以下命令升级：

    [ opam upgrade coq-quickchick ]

    （QuickChick 2.2 将自动派生实例的命令从 [Derive] 重命名为 [QCDerive]，
    因此本书中的示例无法在旧版本中编译。）

    [QuickChickInterface] 一章用作 QuickChick 的参考手册，
    全书其余部分则循序渐进地讲解其各项特性。 *)

(* ################################################################# *)
(** * 实践 *)
(* ================================================================= *)
(** ** 推荐的引用格式 *)

(** 若想在自己的作品中引用本卷，请采用以下格式：

    @book            {Lampropoulos:SF4,
    author       =   {Leonidas Lampropoulos and Benjamin C. Pierce},
    editor       =   {Benjamin C. Pierce},
    title        =   "QuickChick：Rocq 基于性质的测试",
    series       =   "Software Foundations",
    volume       =   "4",
    year         =   "2026",
    publisher    =   "Electronic textbook",
    note         =   {Version 2.1, \URL{http://softwarefoundations.cis.upenn.edu} },
    }
*)

(* ################################################################# *)
(** * 鸣谢 *)

(** 【《软件基础》】系列的开发获得了美国国家科学基金会（NSF）的部分资助
    （NSF Expeditions 资助项目 1521523 号，
    【深度规约科学|The Science of Deep Specification】）。
    本卷的编写工作还获得了 NSF 资助项目 1421243 号的支持
    （【面向语言设计的随机测试|Random Testing for Language Design】）。 *)

(* 2026-12-11 18:12 *)
