import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.HalfAddresses
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = tl.where(r6_z < $(64), (tl.cast((r6_z - $(0)), tl.int64) * tl.full([], $(2), dtype=tl.int64)), (tl.full([], $(1), dtype=tl.int64) + (tl.cast((r6_z - $(64)), tl.int64) * tl.full([], $(2), dtype=tl.int64))))
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vcat_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 128=candidate6 := rfl

def runCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (fit : rows≤128) (out : rows≤b "candidate_vcat") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out


theorem frameCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat" ∨ rows ≤ i) :
    (runCandidate6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat" _ _ r i outside

#axiomsClean safeCandidate6
#axiomsClean frameCandidate6

end
end VeriTile.Triton.FP.RopeLayout.Interleave
