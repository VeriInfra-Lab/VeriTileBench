import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromQuery

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf supported16 supported32 supportedUntyped)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (from_left)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev caps := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def code (rows cols : Nat) : ComputeKernel :=
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_9_ptr : RegionName := "vmm_9"
  triton {
    r124_row = tl.arange($(rows))
    r124_col = tl.arange($(cols))
    r124_lane = tl.arange($(256))
    r124_left = tl.load($(vto_copy_27_ptr) + ((((((r124_row[:, None] * $(256)) + r124_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r124_row[:, None] * $(256)) + r124_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r124_row[:, None] * $(256)) + r124_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r124_right = tl.load($(vto_copy_ptr) + (((r124_lane[:, None] % $(256)) * $(512)) + (r124_col[None, :] % $(512))), dtype=tl.bfloat16)
    r124_value = tl.dot(r124_left, r124_right)
    r124_value = r124_value.to(tl.bfloat16)
    tl.store($(vmm_9_ptr) + ((r124_row[:, None] * $(512)) + r124_col[None, :]), r124_value)
  }

private def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows cols).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, arithmetic]
  try rfl

private theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rh : rows ≤ 256) (ch : cols ≤ 512)
    (left : 65536 ≤ caps "vto_copy_27") (right : 131072 ≤ caps "vto_copy")
    (out : 131072 ≤ caps "vmm_9") :
    Safety.traceSafeList (arithmetic rest) caps (code rows cols).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, arithmetic,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ left
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 256 512).surfaceBody = (Kernels.original.surfaceBody.drop 654).take 8 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)  :
    ∃ t, Trace (arithmetic rest) caps ((Kernels.original.surfaceBody.drop 654).take 8) s t := by
  let t := evaluate rest 256 512 s
  have checked : Trace (arithmetic rest) caps (code 256 512).surfaceBody s t.val :=
    ⟨t.property,safe rest 256 512 s (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin checked source⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromQuery
