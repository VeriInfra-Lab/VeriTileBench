import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail17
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

def widthOriginal19 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_10_ptr : RegionName := "vmul_10"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = (tl.load($(input0_ptr) + ((((r19_z / $(262144)) % $(2)) * $(262144)) + (((r19_z / $(16384)) % $(16)) * $(16384)) + (((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16) * tl.load($(vto_copy_3_ptr) + ((((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vmul_10_ptr) + r19_z, r19_value)
  }

theorem widthOriginal19_exact : widthOriginal19 524288=original19 := rfl

def runOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "input0") (read1 : 16384 ≤ b "vto_copy_3") (fit : rows≤524288) (out : rows≤b "vmul_10") :
    Safety.traceSafeList (model rest) b (widthOriginal19 rows).surfaceBody s := by
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 16384 by omega).trans_le read1

theorem frameOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_10" ∨ rows ≤ i) :
    (runOriginal19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal19]
  exact DenseRoundtrip.dense_frame rows "vmul_10" _ _ r i outside

#axiomsClean safeOriginal19
#axiomsClean frameOriginal19

def widthCandidate18 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.where((((r18_z % $(128)) >= $(128)) & ((r18_z % $(128)) < $(128)) & (((r18_z % $(128)) - $(128)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r18_z / $(2048)) % $(2)) * $(262144)) + (((r18_z / $(128)) % $(16)) * $(16384)) + (((r18_z / $(4096)) % $(128)) * $(128)) + ((((r18_z % $(128)) - $(128)) + $(128)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r18_z, r18_value)
  }

theorem widthCandidate18_exact : widthCandidate18 524288=candidate18 := rfl

def runCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "input0") (fit : rows≤524288) (out : rows≤b "candidate_vslice_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate18 rows).surfaceBody s := by
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward" ∨ rows ≤ i) :
    (runCandidate18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate18]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward" _ _ r i outside

#axiomsClean safeCandidate18
#axiomsClean frameCandidate18

theorem balancedGradient19 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : positionLayout i < rowsB)
    (inputs : ∀ j, j < 524288 → s.mem "input0" j = t.mem "input0" j)
    (trig : ∀ j, j < 16384 → s.mem "vto_copy_3" j = t.mem "candidate_vto_copy_2" j) :
    (runOriginal19 rest rowsA s).val.mem "vmul_10" (inputLayout i) =
      (runCandidate16 rest rowsB t).val.mem "candidate_vmul_8" (positionLayout i) := by
  simp only [runOriginal19,runCandidate16]
  rw [PointwiseScratch.dense_at rowsA "vmul_10" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "candidate_vmul_8" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat]
  have oinput := congrArg inputLayout (input_coordinates i)
  have ninput := congrArg inputLayout (position_coordinates i)
  have ophase := congrArg phaseIndex (input_coordinates i)
  have nphase := congrArg phaseIndex (position_coordinates i)
  have inputPair := inputs (inputLayout i) (inputLayout_bound i)
  have phasePair := trig (phaseIndex i) (phaseIndex_bound i)
  dsimp only [inputLayout,positionLayout,inputCoordinates,positionCoordinates,phaseIndex] at oinput ninput ophase nphase inputPair phasePair ⊢
  rw [oinput,ninput,ophase,nphase,inputPair,phasePair]


#axiomsClean balancedGradient19

end
end VeriTile.Triton.FP.RopeLayout.Gradient
