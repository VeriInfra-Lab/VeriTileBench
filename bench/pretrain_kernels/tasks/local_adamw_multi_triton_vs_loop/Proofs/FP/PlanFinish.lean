import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

open VeriTile Triton FP.Structural
noncomputable section

/-- Name the intermediate states so transport does not reduce a full tile execution. -/
inductive Plan.StateSequence {M : Algebra Word} : List (Plan M) → State Word → State Word → Prop
  | nil (s : State Word) : StateSequence [] s s
  | cons {p : Plan M} {tail : List (Plan M)} {s t : State Word}
      (next : State Word) (executed : (p.execute s).finish = next)
      (rest : StateSequence tail next t) : StateSequence (p :: tail) s t

theorem Plan.join_finish_of_states {M : Algebra Word} {plans : List (Plan M)} {s t : State Word}
    (steps : Plan.StateSequence plans s t) : ((Plan.join plans).execute s).finish = t := by
  induction steps with
  | nil start => exact join_finish_nil _ start
  | @cons p tail start finish next executed rest ih =>
    exact (join_finish_cons p tail start).trans
      ((congrArg (fun a => ((Plan.join tail).execute a).finish) executed).trans ih)

#axiomsClean Plan.join_finish_of_states

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
