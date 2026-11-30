import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Probability

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.MoETopKRenorm
  (Axes probabilityCode probability_safe probStage probabilityState probabilityRegs probability_mem_generic
    matrixScatter matrixScatter_frame matrixScatter_at zerosWith normalizedWeightWith)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
attribute [local irreducible] matrixScatter

structure SeedFacts (M : Algebra Carrier) (before after : State Carrier) : Prop where
  axes : Axes after
  input : after.regs .bf16 [16,2048] "x"=before.regs .bf16 [16,2048] "x"
  frame : ∀ (r : RegionName) i, r≠"out" → r≠"route_prob" → after.mem r i=before.mem r i
  weights : ∀ (i : Fin 16) (j : Fin 6), after.mem "route_prob" (i.val*6+j.val)=
    Cell.mk .bf16 (normalizedWeightWith M Bool.false before.mem (i,j,PUnit.unit))
  output : ∀ (i : Fin 16) (j : Fin 2048), after.mem "out" (i.val*2048+j.val)=Cell.mk .bf16 (zerosWith M (i,j,PUnit.unit))

theorem seed_result (M : Algebra Carrier) (bounds : RegionName→Nat) (s : State Carrier)
    (axes : Axes s) (score : 96 ≤ bounds "route_score") (probability : 96 ≤ bounds "route_prob")
    (out : 32768 ≤ bounds "out") :
    ∃ t, run M (probabilityCode Bool.false) s=some t ∧
      Safety.traceSafeList M bounds (probabilityCode Bool.false) s ∧ SeedFacts M s t := by
  let t := probStage M Bool.false s axes
  have mem := probability_mem_generic M Bool.false s axes
  refine ⟨t.val,t.property,probability_safe M Bool.false bounds score probability out s axes,?_,?_,?_,?_,?_⟩
  · constructor <;>
      simp [t,probStage,probabilityState,probabilityRegs,matrixScatter,State.setReg,State.scatter_regs,
        axes.tokens,axes.hidden,axes.experts,axes.slots,axes.intermediate]
  · simp [t,probStage,probabilityState,probabilityRegs,matrixScatter,State.setReg,State.scatter_regs]
  · intro r i output prob
    exact (congrFun (congrFun mem r) i).trans
      ((matrixScatter_frame _ _ i output).trans (matrixScatter_frame _ _ i prob))
  · intro i j
    exact written_with_value M s axes i j _ rfl
  · intro i j
    have same := congrArg (fun f : RegionName→Nat→Cell Carrier=>f "out" (i.val*2048+j.val)) mem
    exact same.trans (matrixScatter_at "out" (fun x=>Cell.mk .bf16 (zerosWith M x)) _ i j)

#axiomsClean seed_result
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
