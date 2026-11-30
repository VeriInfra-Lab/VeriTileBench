import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromKey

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
  let vcat_6_ptr : RegionName := "vcat_6"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_7_ptr : RegionName := "vmm_7"
  triton {
    r108_row = tl.arange($(rows))
    r108_col = tl.arange($(cols))
    r108_lane = tl.arange($(576))
    r108_left = tl.load($(vcat_6_ptr) + ((((((r108_row[:, None] * $(576)) + r108_lane[None, :]) / $(73728)) % $(2)) * $(73728)) + (((((r108_row[:, None] * $(576)) + r108_lane[None, :]) / $(576)) % $(128)) * $(576)) + (((r108_row[:, None] * $(576)) + r108_lane[None, :]) % $(576))), dtype=tl.bfloat16)
    r108_right = tl.load($(vto_copy_3_ptr) + (((r108_lane[:, None] % $(576)) * $(512)) + (r108_col[None, :] % $(512))), dtype=tl.bfloat16)
    r108_value = tl.dot(r108_left, r108_right)
    r108_value = r108_value.to(tl.bfloat16)
    tl.store($(vmm_7_ptr) + ((r108_row[:, None] * $(512)) + r108_col[None, :]), r108_value)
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
    (left : 147456 ≤ caps "vcat_6") (right : 294912 ≤ caps "vto_copy_3")
    (out : 131072 ≤ caps "vmm_7") :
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
    (code 256 512).surfaceBody = (Kernels.original.surfaceBody.drop 567).take 8 := rfl

private def address {rows cols : Nat} (i : TileIndex [rows, cols]) : Nat :=
  i.1.val * 512 + i.2.1.val

private theorem injective (rows cols : Nat) (fit : cols ≤ 512) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word (rest : Algebra Word) (rows cols : Nat) (r : 0 < rows) (c : 0 < cols)
    (fit : cols ≤ 512) (s : State Word) (input : s.mem "vcat_6" 0 = nan) :
    (evaluate rest rows cols s).val.mem "vmm_7" 0 = nan := by
  let firstCell : TileIndex [rows, cols] := (⟨0,r⟩,⟨0,c⟩,PUnit.unit)
  simp only [evaluate]
  have zero : address firstCell = 0 := rfl
  change _ = nan
  rw [← zero]
  erw [State.scatter_readback "vmm_7" (@address rows cols) _ _ firstCell (injective rows cols fit)]
  apply from_left (withBf16Sums (primitive (withKeyWidth rest))) _ _ firstCell (0 : Fin 576)
  simp only [firstCell, Fin.val_mk, Fin.val_zero, Nat.zero_add, Nat.add_zero,
    Nat.zero_mul, Nat.zero_div, Nat.zero_mod, Nat.mul_zero]
  rw [input, read_bf]

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : s.mem "vcat_6" 0 = nan) :
    ∃ t, Trace (arithmetic rest) caps ((Kernels.original.surfaceBody.drop 567).take 8) s t ∧ t.mem "vmm_7" 0 = nan := by
  let t := evaluate rest 256 512 s
  have checked : Trace (arithmetic rest) caps (code 256 512).surfaceBody s t.val :=
    ⟨t.property,safe rest 256 512 s (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin checked source, word rest 256 512 (by decide) (by decide) (by decide) s input⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromKey
