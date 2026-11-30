import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailDense
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Source

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceHeadReduction
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4Shape.AbsorbDX
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 25000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

open local_mla_fa4_absorb_varlen_dx.ReferenceTailDense (HasBf16Sums)

def width92 (rows : Nat) : ComputeKernel :=
  let vbmm_4_ptr : RegionName := "vbmm_4"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r89_z = tl.arange($(rows))
    r89_lane = tl.arange($(8))
    r89_value = tl.sum(tl.load($(vbmm_4_ptr) + ((r89_lane[None, :] * $(32768)) + ((r89_z[:, None] % $(64)) * $(128)) + ((r89_z[:, None] / $(64)) % $(128)) + $(24576)), dtype=tl.bfloat16), axis=1)
    r89_value = r89_value.to(tl.bfloat16)
    r89_value = tl.broadcast_to(r89_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r89_z, r89_value)
  }

theorem width92_exact : (width92 8192).surfaceBody = (Kernels.original.surfaceBody.drop 460).take 6 := rfl

def run92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (width92 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [width92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat]
  rw [sums]
  simp [withBf16Sums, State.setReg, Option.bind, State.scatter_regs]
  try rfl

theorem safe92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vbmm_4") (fit : rows≤8192) (out : rows≤b "vsum_1") :
    Safety.traceSafeList (model rest) b (width92 rows).surfaceBody s := by
  simp [width92,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,model,selectedOrder,selectedScalar,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  rw [sums]
  simp [withBf16Sums, State.setReg, Option.bind, State.scatter_regs, Safety.safeAddress,
    Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ src0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] run92 in
theorem trace92 (rest : Algebra Word) (sums : HasBf16Sums rest) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (src0 : 262144≤b "vbmm_4") (fit : rows≤8192) (out : rows≤b "vsum_1") :
    ∃ t, Trace (model rest) b (width92 rows).surfaceBody s t := by
  let t := run92 rest sums rows s
  exact ⟨t.val,⟨t.property,safe92 rest sums rows s b src0 fit out⟩⟩

#axiomsClean trace92
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceHeadReduction
