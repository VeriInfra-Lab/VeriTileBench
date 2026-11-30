import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop_wide.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.UniformModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateInputCopy

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(35904)) % $(3)) * $(35904)) + (((r0_z / $(cols)) % $(35904/cols)) * $(cols)) + (r0_z % $(cols))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

theorem narrow_source : (code 107712 136).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[0]! := rfl

theorem wide_source : (code 107712 264).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[0]! := rfl

theorem input_address (i cols : Nat) (layout : cols = 136 ∨ cols = 264) :
    i / 35904 % 3 * 35904 + i / cols % (35904 / cols) * cols + i % cols < 107712 := by
  rcases layout with rfl | rfl <;> omega

def execute (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows cols).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (bounds : RegionName → Nat)
    (input : 107712 ≤ bounds "input0") (output : rows ≤ bounds "candidate_vto_copy") :
    Safety.traceSafeList (model rest) bounds (code rows cols).surfaceBody s := by
  rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vto_copy" ∨ rows ≤ i) :
    (execute rest rows cols s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

theorem words (rest : Algebra Word) (rows cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (x : FP.Value .bf16)
    (source : ∀ i < 107712, s.mem "input0" i = Cell.mk .bf16 (store16 x)) :
    ∀ i < rows, (execute rest rows cols s).val.mem "candidate_vto_copy" i =
      Cell.mk .real (store32 (to32 x)) := by
  rcases layout with rfl | rfl <;> intro i inside <;> simp only [execute] <;>
    rw [PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ i inside] <;>
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk]
  · rw [source _ (input_address i 136 (Or.inl rfl)), Cell.read_same]
    rfl
  · rw [source _ (input_address i 264 (Or.inr rfl)), Cell.read_same]
    rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean input_address
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateInputCopy
