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

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vneg_ptr : RegionName := "vneg"
  let vcat_2_ptr : RegionName := "vcat_2"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.where((r16_z % $(128)) < $(64), tl.load($(vneg_ptr) + ((((r16_z / $(262144)) % $(2)) * $(131072)) + (((r16_z / $(16384)) % $(16)) * $(8192)) + (((r16_z / $(128)) % $(128)) * $(64)) + (((r16_z % $(128)) - $(0)) % $(64))), dtype=tl.bfloat16), tl.load($(input0_ptr) + ((((r16_z / $(262144)) % $(2)) * $(262144)) + (((r16_z / $(16384)) % $(16)) * $(16384)) + (((r16_z / $(128)) % $(128)) * $(128)) + (((r16_z % $(128)) - $(64)) % $(128))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r16_z, r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 524288=original16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 262144 ≤ b "vneg") (read1 : 524288 ≤ b "input0") (fit : rows≤524288) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 262144 by omega).trans_le read0
    | exact (show _ < 524288 by omega).trans_le read1

theorem frameOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal16]
  exact DenseRoundtrip.dense_frame rows "vcat_2" _ _ r i outside

#axiomsClean safeOriginal16
#axiomsClean frameOriginal16

def widthCandidate15 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = tl.where((r15_z % $(128)) < $(64), tl.load($(candidate_vneg_ptr) + ((((r15_z / $(4096)) % $(128)) * $(2048)) + (((r15_z / $(2048)) % $(2)) * $(1024)) + (((r15_z / $(128)) % $(16)) * $(64)) + (((r15_z % $(128)) - $(0)) % $(64))), dtype=tl.bfloat16), tl.load($(input0_ptr) + ((((r15_z / $(2048)) % $(2)) * $(262144)) + (((r15_z / $(128)) % $(16)) * $(16384)) + (((r15_z / $(4096)) % $(128)) * $(128)) + (((r15_z % $(128)) - $(64)) % $(128))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(candidate_vcat_1_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 524288=candidate15 := rfl

def runCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 262144 ≤ b "candidate_vneg") (read1 : 524288 ≤ b "input0") (fit : rows≤524288) (out : rows≤b "candidate_vcat_1") :
    Safety.traceSafeList (model rest) b (widthCandidate15 rows).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | exact (show _ < 262144 by omega).trans_le read0
    | exact (show _ < 524288 by omega).trans_le read1

theorem frameCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_1" ∨ rows ≤ i) :
    (runCandidate15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_1" _ _ r i outside

#axiomsClean safeCandidate15
#axiomsClean frameCandidate15


def originalRotateWord (s : State Word) (n : Nat) : Word :=
  if n%128<64 then
    (s.mem "vneg" (n/262144%2*131072+n/16384%16*8192+n/128%128*64+n%64)).read .bf16
  else
    (s.mem "input0" (n/262144%2*262144+n/16384%16*16384+n/128%128*128+(n%128-64)%128)).read .bf16

def candidateRotateWord (s : State Word) (n : Nat) : Word :=
  if n%128<64 then
    (s.mem "candidate_vneg" (n/4096%128*2048+n/2048%2*1024+n/128%16*64+n%64)).read .bf16
  else
    (s.mem "input0" (n/2048%2*262144+n/128%16*16384+n/4096%128*128+(n%128-64)%128)).read .bf16

private theorem original16_memory (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal16 rest rows s).val.mem "vcat_2" i.val =
      Cell.mk .bf16 ((model rest).cast none .bf16 .bf16 (originalRotateWord s i.val)) := by
  simp only [runOriginal16]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ _ i.isLt]
  have modEq : i.val%128%64=i.val%64 := by omega
  simp [originalRotateWord,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,modEq]

private theorem candidate15_memory (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidate15 rest rows s).val.mem "candidate_vcat_1" i.val =
      Cell.mk .bf16 ((model rest).cast none .bf16 .bf16 (candidateRotateWord s i.val)) := by
  simp only [runCandidate15]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_1" _ _ _ i.isLt]
  have modEq : i.val%128%64=i.val%64 := by omega
  simp [candidateRotateWord,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,modEq]

private theorem low_from_high (n : Nat) (high : 64 ≤ n % 128) :
    (n % 128 - 64) % 128 = n % 128 % 64 := by omega

private theorem original_rotate_normalized (s : State Word) (n : Nat) :
    originalRotateWord s n =
      if (inputCoordinates n).2.2.2.val < 64 then
        (s.mem "vneg" (inputHalf (halfWidth (inputCoordinates n)))).read .bf16
      else
        (s.mem "input0" (inputLayout (lowerHalf (halfWidth (inputCoordinates n))))).read .bf16 := by
  unfold originalRotateWord inputCoordinates inputHalf halfWidth lowerHalf inputLayout
  dsimp only
  by_cases h : n % 128 < 64
  · have modEq : n % 128 % 64 = n % 64 := by omega
    rw [if_pos h,if_pos h,modEq]
  · rw [if_neg h,if_neg h,low_from_high n (by omega)]

private theorem candidate_rotate_normalized (s : State Word) (n : Nat) :
    candidateRotateWord s n =
      if (positionCoordinates n).2.2.2.val < 64 then
        (s.mem "candidate_vneg" (positionHalf (halfWidth (positionCoordinates n)))).read .bf16
      else
        (s.mem "input0" (inputLayout (lowerHalf (halfWidth (positionCoordinates n))))).read .bf16 := by
  unfold candidateRotateWord positionCoordinates positionHalf halfWidth lowerHalf inputLayout
  dsimp only
  by_cases h : n % 128 < 64
  · have modEq : n % 128 % 64 = n % 64 := by omega
    rw [if_pos h,if_pos h,modEq]
  · rw [if_neg h,if_neg h,low_from_high n (by omega)]

private theorem rotation_words (s t : State Word) (i : Coordinate)
    (inputs : ∀ j, j < 524288 → s.mem "input0" j = t.mem "input0" j)
    (negative : ∀ j : HalfCoordinate, s.mem "vneg" (inputHalf j) = t.mem "candidate_vneg" (positionHalf j)) :
    originalRotateWord s (inputLayout i) = candidateRotateWord t (positionLayout i) := by
  rw [original_rotate_normalized,candidate_rotate_normalized,input_coordinates,position_coordinates]
  rw [negative (halfWidth i),inputs _ (inputLayout_bound (lowerHalf (halfWidth i)))]

theorem balancedTail16 (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : positionLayout i < rowsB)
    (inputs : ∀ j, j < 524288 → s.mem "input0" j = t.mem "input0" j)
    (negative : ∀ j : HalfCoordinate, s.mem "vneg" (inputHalf j) = t.mem "candidate_vneg" (positionHalf j)) :
    (runOriginal16 rest rowsA s).val.mem "vcat_2" (inputLayout i) =
      (runCandidate15 rest rowsB t).val.mem "candidate_vcat_1" (positionLayout i) := by
  rw [original16_memory rest rowsA s ⟨inputLayout i,insideA⟩,
      candidate15_memory rest rowsB t ⟨positionLayout i,insideB⟩]
  exact congrArg (fun w => Cell.mk .bf16 ((model rest).cast none .bf16 .bf16 w)) (rotation_words s t i inputs negative)

#axiomsClean balancedTail16

end
end VeriTile.Triton.FP.RopeLayout.Forward
