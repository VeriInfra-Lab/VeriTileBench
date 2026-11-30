import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.HalfAddresses
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Triton.FP.RopeLayout.Forward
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

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vcat_2_ptr : RegionName := "vcat_2"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vcat_2_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(16384)) % $(16)) * $(16384)) + (((r17_z / $(128)) % $(128)) * $(128)) + (r17_z % $(128))), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r17_z / $(128)) % $(128)) * $(128)) + (r17_z % $(128))), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vmul_6_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 524288=original17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "vcat_2") (read1 : 16384 ≤ b "vto_copy_4") (fit : rows≤524288) (out : rows≤b "vmul_6") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_6" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "vmul_6" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(candidate_vcat_1_ptr) + ((((r16_z / $(4096)) % $(128)) * $(4096)) + (((r16_z / $(2048)) % $(2)) * $(2048)) + (((r16_z / $(128)) % $(16)) * $(128)) + (r16_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_3_ptr) + ((((r16_z / $(4096)) % $(128)) * $(128)) + (r16_z % $(128))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(candidate_vmul_6_ptr) + r16_z, r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 524288=candidate16 := rfl

def runCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "candidate_vcat_1") (read1 : 16384 ≤ b "candidate_vto_copy_3") (fit : rows≤524288) (out : rows≤b "candidate_vmul_6") :
    Safety.traceSafeList (model rest) b (widthCandidate16 rows).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_6" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_6" _ _ r i outside

#axiomsClean safeCandidate16
#axiomsClean frameCandidate16


theorem balancedTail17 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : positionLayout i < rowsB)
    (rotation : ∀ j : Coordinate, s.mem "vcat_2" (inputLayout j) = t.mem "candidate_vcat_1" (positionLayout j))
    (trig : ∀ j, j < 16384 → s.mem "vto_copy_4" j = t.mem "candidate_vto_copy_3" j) :
    (runOriginal17 rest rowsA s).val.mem "vmul_6" (inputLayout i) =
      (runCandidate16 rest rowsB t).val.mem "candidate_vmul_6" (positionLayout i) := by
  simp only [runOriginal17,runCandidate16]
  rw [PointwiseScratch.dense_at rowsA "vmul_6" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "candidate_vmul_6" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  have oinput := congrArg inputLayout (input_coordinates i)
  have ninput := congrArg positionLayout (position_coordinates i)
  have ophase := congrArg phaseIndex (input_coordinates i)
  have nphase := congrArg phaseIndex (position_coordinates i)
  have inputPair := rotation i
  have phasePair := trig (phaseIndex i) (phaseIndex_bound i)
  dsimp only [inputLayout,positionLayout,inputCoordinates,positionCoordinates,phaseIndex] at oinput ninput ophase nphase inputPair phasePair ⊢
  rw [oinput,ninput,ophase,nphase,inputPair,phasePair]

#axiomsClean balancedTail17

end
end VeriTile.Triton.FP.RopeLayout.Forward
