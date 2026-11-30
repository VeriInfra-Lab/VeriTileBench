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

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(input0_ptr) + ((((r14_z / $(262144)) % $(2)) * $(262144)) + (((r14_z / $(16384)) % $(16)) * $(16384)) + (((r14_z / $(128)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r14_z / $(128)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vmul_9_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 524288=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "input0") (read1 : 16384 ≤ b "vto_copy_4") (fit : rows≤524288) (out : rows≤b "vmul_9") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_9" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vmul_9" _ _ r i outside

#axiomsClean safeOriginal14
#axiomsClean frameOriginal14

def widthCandidate13 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = (tl.load($(input0_ptr) + ((((r13_z / $(2048)) % $(2)) * $(262144)) + (((r13_z / $(128)) % $(16)) * $(16384)) + (((r13_z / $(4096)) % $(128)) * $(128)) + (r13_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_3_ptr) + ((((r13_z / $(4096)) % $(128)) * $(128)) + (r13_z % $(128))), dtype=tl.bfloat16))
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(candidate_vmul_7_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 524288=candidate13 := rfl

def runCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "input0") (read1 : 16384 ≤ b "candidate_vto_copy_3") (fit : rows≤524288) (out : rows≤b "candidate_vmul_7") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_7" ∨ rows ≤ i) :
    (runCandidate13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_7" _ _ r i outside

#axiomsClean safeCandidate13
#axiomsClean frameCandidate13

theorem balancedGradient14 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : positionLayout i < rowsB)
    (inputs : ∀ j, j < 524288 → s.mem "input0" j = t.mem "input0" j)
    (trig : ∀ j, j < 16384 → s.mem "vto_copy_4" j = t.mem "candidate_vto_copy_3" j) :
    (runOriginal14 rest rowsA s).val.mem "vmul_9" (inputLayout i) =
      (runCandidate13 rest rowsB t).val.mem "candidate_vmul_7" (positionLayout i) := by
  simp only [runOriginal14,runCandidate13]
  rw [PointwiseScratch.dense_at rowsA "vmul_9" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "candidate_vmul_7" _ _ _ insideB]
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


#axiomsClean balancedGradient14

end
end VeriTile.Triton.FP.RopeLayout.Gradient
