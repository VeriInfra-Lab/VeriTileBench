import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromQuery

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sixteen16 queryWord bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (bf16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open Arithmetic (withBf16Add withBf16Negate)
open GradientModel (withLiterals)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev caps := WitnessInput.bounds
abbrev machine := GradientModel.candidate

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_55_ptr : RegionName := "candidate_vto_copy_55"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_11_ptr : RegionName := "candidate_vmm_11"
  triton {
    r191_row = tl.arange($(rows))
    r191_col = tl.arange($(cols))
    r191_lane = tl.arange($(256))
    r191_left = tl.load($(candidate_vto_copy_55_ptr) + ((((((r191_row[:, None] * $(256)) + r191_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r191_row[:, None] * $(256)) + r191_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r191_row[:, None] * $(256)) + r191_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r191_right = tl.load($(candidate_vto_copy_ptr) + (((r191_lane[:, None] % $(256)) * $(512)) + (r191_col[None, :] % $(512))), dtype=tl.bfloat16)
    r191_value = tl.dot(r191_left, r191_right)
    r191_value = r191_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_11_ptr) + ((r191_row[:, None] * $(512)) + r191_col[None, :]), r191_value)
  }
abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r191_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r191_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [256] "r191_lane" = some (fun i => i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (machine rest) caps (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeOp.eq_def]

def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (machine rest) (matCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [matCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes]
  try rfl

theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 256) (ch : cols ≤ 512)
    (left : 65536 ≤ caps "candidate_vto_copy_55") (right : 131072 ≤ caps "candidate_vto_copy")
    (out : 131072 ≤ caps "candidate_vmm_11") :
    Safety.traceSafeList (machine rest) caps (matCode rows cols) s := by
  simp [matCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes,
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

theorem source :
    (code 256 512).surfaceBody = (Kernels.candidate.surfaceBody.drop 974).take 8 := rfl

def address {rows cols : Nat} (i : TileIndex [rows, cols]) : Nat :=
  i.1.val * 512 + i.2.1.val

theorem injective (rows cols : Nat) (fit : cols ≤ 512) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

#axiomsClean prepare_safe
#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromQuery
