import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRegisters
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.ZeroStage

open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open SortExecution (reg reg_eq_iff)

noncomputable section
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def code (stem : String) (out : RegionName) : List ComputeStmt :=
  [.assign .nat [512] (reg stem .rowIndex) (.alg (.arange 512)),
   .assign .int [] (reg stem .value) (.alg (.full [] (.constInt 0))),
   .assign .int [512] (reg stem .value) (.alg (.broadcast (.ref .int [] (reg stem .value)) [512])),
   .store .int [512] (.region (Region.cast out) (.ref .nat [512] (reg stem .rowIndex)))
     (.alg (.ref .int [512] (reg stem .value))) .none]

def evaluate {α : Type} [Inhabited α] (stem : String) (out : RegionName) (M : Algebra α)
    (s : State α) : {t : State α // run M (code stem out) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff,
    Option.bind, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Region.cast,
    store, State.scatter_regs]
  rfl

theorem safe {α : Type} [Inhabited α] (stem : String) (out : RegionName) (M : Algebra α)
    (s : State α) (b : RegionName → Nat) (fit : 512 ≤ b out) :
    Safety.traceSafeList M b (code stem out) s := by
  simp [code, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff,
    Option.bind, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Region.cast,
    store, State.scatter_regs, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  intro lane
  exact lane.isLt.trans_le fit

theorem execute {α : Type} [Inhabited α] (stem : String) (out : RegionName) (M : Algebra α)
    (s : State α) (b : RegionName → Nat) (fit : 512 ≤ b out) :
    ∃ t, Trace M b (code stem out) s t ∧ Frames [(out, 512)] s t ∧
      ∀ off < 512, t.mem out off = Cell.mk .int 0 := by
  let t := evaluate stem out M s
  refine ⟨t.val, ⟨t.property, safe stem out M s b fit⟩, ?_, ?_⟩
  · intro r off outside
    change (evaluate stem out M s).val.mem r off = s.mem r off
    simp only [evaluate]
    exact dense_frame 512 out _ _ r off (outside (out, 512) (by simp))
  · intro off inside
    change (evaluate stem out M s).val.mem out off = Cell.mk .int 0
    simp only [evaluate]
    exact dense_at 512 out _ _ off inside

theorem original_first_source :
    StageSources.originalStages[13]! = code "r13" "vto_copy_1" := rfl

theorem candidate_first_source :
    StageSources.candidateStages[13]! = code "r13" "candidate_vto_copy_1" := rfl

theorem original_second_source :
    StageSources.originalStages[28]! = code "r28" "vto_copy_4" := rfl

theorem candidate_second_source :
    StageSources.candidateStages[28]! = code "r28" "candidate_vto_copy_4" := rfl

#axiomsClean execute
#axiomsClean original_first_source
#axiomsClean candidate_first_source
#axiomsClean original_second_source
#axiomsClean candidate_second_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.ZeroStage
