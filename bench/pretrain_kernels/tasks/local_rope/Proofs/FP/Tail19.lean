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

def widthOriginal19 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_ptr : RegionName := "vadd"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vadd_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(16384)) % $(16)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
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
    (read0 : 524288 ≤ b "vadd") (fit : rows≤524288) (out : rows≤b "out") :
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

theorem frameOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal19]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal19
#axiomsClean frameOriginal19

def widthCandidate18 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.where((r18_z % $(128)) < $(128), tl.load($(candidate_vadd_ptr) + ((((r18_z / $(4096)) % $(128)) * $(4096)) + (((r18_z / $(2048)) % $(2)) * $(2048)) + (((r18_z / $(128)) % $(16)) * $(128)) + (((r18_z % $(128)) - $(0)) % $(128))), dtype=tl.bfloat16), tl.load($(input0_ptr) + ((((r18_z / $(2048)) % $(2)) * $(262144)) + (((r18_z / $(128)) % $(16)) * $(16384)) + (((r18_z / $(4096)) % $(128)) * $(128)) + ((((r18_z % $(128)) - $(128)) + $(128)) % $(128))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r18_z, r18_value)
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
    (read0 : 524288 ≤ b "candidate_vadd") (read1 : 524288 ≤ b "input0") (fit : rows≤524288) (out : rows≤b "candidate_vcat_2") :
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
    | exact (show _ < 524288 by omega).trans_le read1

theorem frameCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (runCandidate18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate18]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean safeCandidate18
#axiomsClean frameCandidate18

def widthCandidate19 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vcat_2_ptr) + ((((z / $(128)) % $(128)) * $(4096)) + (((z / $(262144)) % $(2)) * $(2048)) + (((z / $(16384)) % $(16)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate19_exact : widthCandidate19 524288=candidate19 := rfl

def runCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "candidate_vcat_2") (fit : rows≤524288) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate19 rows).surfaceBody s := by
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate19]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate19
#axiomsClean frameCandidate19


theorem candidate18_copy_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Coordinate)
    (inside : positionLayout i < rows) :
    (runCandidate18 rest rows s).val.mem "candidate_vcat_2" (positionLayout i) =
      Cell.mk .bf16 ((s.mem "candidate_vadd" (positionLayout i)).read .bf16) := by
  simp only [runCandidate18]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ _ inside]
  have isLow := Nat.mod_lt (positionLayout i) (by decide : 0<128)
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,isLow]
  have atPos := congrArg positionLayout (position_coordinates i)
  dsimp only [positionCoordinates,positionLayout] at atPos ⊢
  rw [atPos]
  rfl

theorem balancedTail19 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : inputLayout i < rowsB)
    (rotated : (s.mem "vadd" (inputLayout i)).read .bf16 =
      (t.mem "candidate_vcat_2" (positionLayout i)).read .bf16) :
    (runOriginal19 rest rowsA s).val.mem "out" (inputLayout i) =
      (runCandidate19 rest rowsB t).val.mem "out" (inputLayout i) := by
  simp only [runOriginal19,runCandidate19]
  rw [PointwiseScratch.dense_at rowsA "out" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "out" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  have left := congrArg inputLayout (input_coordinates i)
  have right := congrArg positionLayout (input_coordinates i)
  dsimp only [inputLayout,positionLayout,inputCoordinates] at left right rotated ⊢
  rw [left,right,rotated]

#axiomsClean candidate18_copy_at
#axiomsClean balancedTail19

end
end VeriTile.Triton.FP.RopeLayout.Forward
