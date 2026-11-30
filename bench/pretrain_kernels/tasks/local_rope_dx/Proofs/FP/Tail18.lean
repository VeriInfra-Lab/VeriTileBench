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

def widthOriginal18 (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = (tl.load($(vslice_backward_ptr) + ((((r18_z / $(262144)) % $(2)) * $(262144)) + (((r18_z / $(16384)) % $(16)) * $(16384)) + (((r18_z / $(128)) % $(128)) * $(128)) + (r18_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r18_z / $(262144)) % $(2)) * $(262144)) + (((r18_z / $(16384)) % $(16)) * $(16384)) + (((r18_z / $(128)) % $(128)) * $(128)) + (r18_z % $(128))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r18_z, r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 524288=original18 := rfl

def runOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "vslice_backward") (read1 : 524288 ≤ b "vslice_backward_1") (fit : rows≤524288) (out : rows≤b "vadd_2") :
    Safety.traceSafeList (model rest) b (widthOriginal18 rows).surfaceBody s := by
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_2" ∨ rows ≤ i) :
    (runOriginal18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal18]
  exact DenseRoundtrip.dense_frame rows "vadd_2" _ _ r i outside

#axiomsClean safeOriginal18
#axiomsClean frameOriginal18

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(candidate_vcat_3_ptr) + ((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_8_ptr) + ((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(candidate_vadd_1_ptr) + r17_z, r17_value)
  }

theorem widthCandidate17_exact : widthCandidate17 524288=candidate17 := rfl

def runCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288 ≤ b "candidate_vcat_3") (read1 : 524288 ≤ b "candidate_vmul_8") (fit : rows≤524288) (out : rows≤b "candidate_vadd_1") :
    Safety.traceSafeList (model rest) b (widthCandidate17 rows).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_1" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_1" _ _ r i outside

#axiomsClean safeCandidate17
#axiomsClean frameCandidate17

end
end VeriTile.Triton.FP.RopeLayout.Gradient
