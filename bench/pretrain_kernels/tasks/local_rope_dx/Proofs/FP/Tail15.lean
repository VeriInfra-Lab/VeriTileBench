import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.HalfAddresses
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Gradient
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

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vneg_2_ptr : RegionName := "vneg_2"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = -tl.load($(vmul_9_ptr) + ((((r15_z / $(131072)) % $(2)) * $(262144)) + (((r15_z / $(8192)) % $(16)) * $(16384)) + (((r15_z / $(64)) % $(128)) * $(128)) + (r15_z % $(64))), dtype=tl.bfloat16)
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vneg_2_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 262144=original15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "vmul_9") (fit : rows≤262144) (out : rows≤b "vneg_2") :
    Safety.traceSafeList (model rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 524288 by omega).trans_le read0

theorem frameOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vneg_2" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vneg_2" _ _ r i outside

#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = -tl.load($(candidate_vmul_7_ptr) + ((((r14_z / $(2048)) % $(128)) * $(4096)) + (((r14_z / $(1024)) % $(2)) * $(2048)) + (((r14_z / $(64)) % $(16)) * $(128)) + (r14_z % $(64))), dtype=tl.bfloat16)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vneg_1_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 262144=candidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "candidate_vmul_7") (fit : rows≤262144) (out : rows≤b "candidate_vneg_1") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 524288 by omega).trans_le read0

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vneg_1" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vneg_1" _ _ r i outside

#axiomsClean safeCandidate14
#axiomsClean frameCandidate14

theorem balancedGradient15 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : HalfCoordinate)
    (insideA : inputHalf i < rowsA) (insideB : positionHalf i < rowsB)
    (inputs : ∀ j : Coordinate, s.mem "vmul_9" (inputLayout j) = t.mem "candidate_vmul_7" (positionLayout j)) :
    (runOriginal15 rest rowsA s).val.mem "vneg_2" (inputHalf i) =
      (runCandidate14 rest rowsB t).val.mem "candidate_vneg_1" (positionHalf i) := by
  simp only [runOriginal15,runCandidate14]
  rw [PointwiseScratch.dense_at rowsA "vneg_2" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "candidate_vneg_1" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  have left := congrArg (inputLayout ∘ lowerHalf) (inputHalf_coordinates i)
  have right := congrArg (positionLayout ∘ lowerHalf) (positionHalf_coordinates i)
  have word := inputs (lowerHalf i)
  simp only [Function.comp_apply] at left right
  dsimp only [inputHalfCoordinates,positionHalfCoordinates,inputHalf,positionHalf,inputLayout,positionLayout,lowerHalf] at left right word ⊢
  rw [left,right,word]

#axiomsClean balancedGradient15


end
end VeriTile.Triton.FP.RopeLayout.Gradient
