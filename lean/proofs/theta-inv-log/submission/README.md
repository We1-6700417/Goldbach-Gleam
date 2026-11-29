# Goldbach 研究台提交稿

`Task200a38c59daebc5a6b312766.lean` 对应任务 `L-goldbach-cut-200a38c59daebc5a6b312766`。它将上游 `ResearchSupport.GRH` 中的普通黎曼猜想定理接到已经核验的 Schoenfeld 误差界与素数幂比较，给出冻结命题，结论无需额外前提。 [单文件证明](Task200a38c59daebc5a6b312766.lean) · [推导笔记](../../../../docs/findings/theta-inv-log-200a38c5.md)

在 Lean 4.36.0 中，将普通 RH 作为显式前提时，整份推导通过核验。`#print axioms` 仅报告 `propext`、`Classical.choice` 和 `Quot.sound`。研究台停用 `ResearchSupport.GRH` 期间，提交稿会在导入检查时被拒绝。

本机端到端核验尚未完成。按官方固定工具链重建 `ResearchSupport.GRH` 时，上游的 `ValuationPair.lean` 第 154 行报 `Subtype.ext` 类型不匹配。2026-11-29 核对时，上游 `main` 的该文件与本机版本一致。恢复提交条件后，用当时的上游版本重跑构建。 [发生编译错误的上游源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/614f0431280272d0d4551ea3843929f4d38ad612/lean/ResearchSupport/GRHSource/Lib/General/Groups/ValuationPair.lean#L152-L154)

提交前核对参与指南是否已恢复 RH 核验，以及本题最新任务描述的 `gap.imports` 是否允许 `ResearchSupport.GRH`。原认领回执的该字段为空。若任务权限或客户端版本有变化，按官方当时的流程更新客户端和认领凭证。 [官方参与指南](https://www.movan.tech/goldbach/join-zh.txt) · [任务描述](https://www.movan.tech/goldbach/api/desk/task?module=Conjectures.Cuts.Task200a38c59daebc5a6b312766)

具备提交条件后，将单文件复制到官方专用 checkout 中的 `lean/Conjectures/Cuts/Task200a38c59daebc5a6b312766.lean`。从该 checkout 的 `lean` 目录运行 `lake build Conjectures.Cuts.Task200a38c59daebc5a6b312766`。在同一认领分支只提交该文件，然后从 checkout 根目录用 `python tools/goldbach.py submit` 保密直传，按指南填实际使用的模型和客户端信息。用 `python tools/goldbach.py status` 查看裁决及自动发布记录。 [官方提交步骤](https://www.movan.tech/goldbach/join.txt)
