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

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = tl.where((((r17_z % $(128)) >= $(0)) & ((r17_z % $(128)) < $(64)) & (((r17_z % $(128)) - $(0)) % $(1) == $(0))), tl.load($(vmul_9_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(16384)) % $(16)) * $(16384)) + (((r17_z / $(128)) % $(128)) * $(128)) + ((((r17_z % $(128)) - $(0)) + $(64)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r17_z, r17_value)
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
    (read0 : 524288 ≤ b "vmul_9") (fit : rows≤524288) (out : rows≤b "vslice_backward_1") :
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

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_1" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_1" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(input0_ptr) + ((((r16_z / $(2048)) % $(2)) * $(262144)) + (((r16_z / $(128)) % $(16)) * $(16384)) + (((r16_z / $(4096)) % $(128)) * $(128)) + (r16_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r16_z / $(4096)) % $(128)) * $(128)) + (r16_z % $(128))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(candidate_vmul_8_ptr) + r16_z, r16_value)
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
    (read0 : 524288 ≤ b "input0") (read1 : 16384 ≤ b "candidate_vto_copy_2") (fit : rows≤524288) (out : rows≤b "candidate_vmul_8") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_8" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_8" _ _ r i outside

#axiomsClean safeCandidate16
#axiomsClean frameCandidate16

end
end VeriTile.Triton.FP.RopeLayout.Gradient
