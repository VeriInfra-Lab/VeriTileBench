import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertExecution
import bench.support.FP.SiluExpansion

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def expertOffset (token : Nat) (i : TileIndex [1,2048]) := token*2048+i.2.1.val

theorem finish_memory (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertActivated rest s token slot) :
    (finishExpert rest token slot s ready).val.mem=
      ((TileShape.allIndices [1,2048]).foldl
        (fun t i=>t.write "out" (expertOffset token i) (Cell.mk .bf16 (outputAfter rest s.mem token slot slot i))) s).mem := by
  simp only [finishExpert, writeExpert, projectDown]
  simp only [FP.SiluExpansion.scatter_memory]
  simp only [expertOffset,outputAfter,expertValue,dotOutput,downInput,ofFloat,toFloat,
    Broadcast.leftIndex,Broadcast.rightIndex,Function.comp_apply,id_eq]

theorem expert_offset_injective (token : Nat) : Function.Injective (expertOffset token) := by
  intro i j same
  have values : i.2.1.val=j.2.1.val := by unfold expertOffset at same; omega
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Fin.ext values) (Subsingleton.elim _ _))

theorem finish_written (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertActivated rest s token slot) (c : Fin 2048) :
    (finishExpert rest token slot s ready).val.mem "out" (token*2048+c.val)=
      Cell.mk .bf16 (outputAfter rest s.mem token slot slot (0,c,PUnit.unit)) := by
  rw [finish_memory]
  exact State.scatter_readback "out" (expertOffset token)
    (fun i=>Cell.mk .bf16 (outputAfter rest s.mem token slot slot i)) s (0,c,PUnit.unit) (expert_offset_injective token)

theorem finish_frame (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertActivated rest s token slot) (r : RegionName) (i : Nat)
    (outside : r≠"out" ∨ ∀ c : Fin 2048, i≠token*2048+c.val) :
    (finishExpert rest token slot s ready).val.mem r i=s.mem r i := by
  rw [finish_memory]
  exact State.scatter_frame "out" (expertOffset token) _ _ r i (outside.imp_right fun h j _=>h j.2.1) s

theorem finish_axes (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertActivated rest s token slot) :
    Axes (finishExpert rest token slot s ready).val := by
  constructor <;> simp [finishExpert, writeExpert, projectDown, State.setReg, State.scatter_regs,ready.axes.tokens,ready.axes.hidden,
    ready.axes.experts,ready.axes.slots,ready.axes.intermediate]

theorem finish_token (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertActivated rest s token slot) :
    (finishExpert rest token slot s ready).val.regs .nat [] "token"=some (fun _=>token) := by
  simp [finishExpert, writeExpert, projectDown, State.setReg, State.scatter_regs,ready.tokenIndex]

#axiomsClean finish_written
#axiomsClean finish_frame
end
end VeriTile.Triton.FP.MoETopKRenorm
