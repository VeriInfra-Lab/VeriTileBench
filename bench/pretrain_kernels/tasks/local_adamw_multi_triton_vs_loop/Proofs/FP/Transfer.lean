import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem Plan.postcondition {M : Algebra Word} (p : Plan M) (s : State Word)
    (P : State Word→Prop) (post : P ((p.execute s).finish)) (t : State Word)
    (ran : run M p.body s=some t) : P t := by
  have equal : (p.execute s).finish=t := Option.some.inj ((p.execute s).done.symm.trans ran)
  rw [←equal]
  exact post

theorem Plan.compose {M : Algebra Word} (first middle gather output : Plan M)
    (source : List ComputeStmt) (binding : source=(Plan.join [first,middle,gather,output]).body)
    (s : State Word) (P Q R : State Word→Prop)
    (start : P ((first.execute s).finish))
    (forward : ∀ a, P a → P ((middle.execute a).finish))
    (gathered : ∀ a, P a → Q ((gather.execute a).finish))
    (result : ∀ a, Q a → R ((output.execute a).finish)) :
    ∃ t, run M source s=some t ∧ Safety.traceSafeList M bounds source s ∧ R t := by
  subst source
  let all := (Plan.join [first,middle,gather,output]).execute s
  refine ⟨all.finish,all.done,all.safe,?_⟩
  simp only [all,Plan.join_finish_cons,Plan.join_finish_nil]
  exact result _ (gathered _ (forward _ start))

#axiomsClean Plan.compose
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
