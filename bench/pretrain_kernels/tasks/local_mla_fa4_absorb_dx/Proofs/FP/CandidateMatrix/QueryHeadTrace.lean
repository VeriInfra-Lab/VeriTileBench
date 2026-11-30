import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.FlatMatrixLoad
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_dx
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
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev caps := WitnessBounds.bounds
abbrev machine := local_mla_fa4_hd256_absorb_dx.GradientModel.candidate

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vcat_11_ptr : RegionName := "candidate_vcat_11"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmm_10_ptr : RegionName := "candidate_vmm_10"
  triton {
    r176_row = tl.arange($(rows))
    r176_col = tl.arange($(cols))
    r176_lane = tl.arange($(1536))
    r176_left = tl.load($(candidate_vcat_11_ptr) + ((((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(196608)) % $(2)) * $(196608)) + (((((((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(196608)) % $(2)) * $(196608)) + (((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(1536)) % $(128)) * $(1536)) + (((r176_row[:, None] * $(1536)) + r176_lane[None, :]) % $(1536))) / $(192)) % $(8)) * $(24576)) + (((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(1536)) % $(128)) * $(192)) + (((((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(196608)) % $(2)) * $(196608)) + (((((r176_row[:, None] * $(1536)) + r176_lane[None, :]) / $(1536)) % $(128)) * $(1536)) + (((r176_row[:, None] * $(1536)) + r176_lane[None, :]) % $(1536))) % $(192))), dtype=tl.bfloat16)
    r176_right = tl.load($(candidate_vto_copy_2_ptr) + (((r176_lane[:, None] % $(1536)) * $(256)) + (r176_col[None, :] % $(256))), dtype=tl.bfloat16)
    r176_value = tl.dot(r176_left, r176_right)
    r176_value = r176_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_10_ptr) + ((r176_row[:, None] * $(256)) + r176_col[None, :]), r176_value)
  }
abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r176_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r176_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [1536] "r176_lane" = some (fun i => i.1.val)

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


def leftPlan : FlatMatrixLoad.Layout :=
  ⟨"r176_row", "r176_lane", "r176_left", ⟨"candidate_vcat_11"⟩,
    (.plus (.plus (.plus (.times (.remainder (.quotient .lane 196608) 2) 196608) (.times (.remainder (.quotient (.plus (.plus (.times (.remainder (.quotient .lane 196608) 2) 196608) (.times (.remainder (.quotient .lane 1536) 128) 1536)) (.remainder .lane 1536)) 192) 8) 24576)) (.times (.remainder (.quotient .lane 1536) 128) 192)) (.remainder (.plus (.plus (.times (.remainder (.quotient .lane 196608) 2) 196608) (.times (.remainder (.quotient .lane 1536) 128) 1536)) (.remainder .lane 1536)) 192))⟩

private def finishCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 4

private theorem mat_split (rows cols : Nat) :
    matCode rows cols = FlatMatrixLoad.instruction leftPlan rows 1536 :: finishCode rows cols := rfl

theorem left_address (idx : Nat) : leftPlan.position.evaluate idx < 393216 := by
  change ((((((idx / 196608) % 2) * 196608) + ((((((((idx / 196608) % 2) * 196608) + (((idx / 1536) % 128) * 1536)) + (idx % 1536)) / 192) % 8) * 24576)) + (((idx / 1536) % 128) * 192)) + ((((((idx / 196608) % 2) * 196608) + (((idx / 1536) % 128) * 1536)) + (idx % 1536)) % 192)) < 393216
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 196608) + (a2 % 8 * 24576)) + (a3 % 128 * 192)) + a4 % 192) < 393216 := by omega
  exact fit (idx / 196608) ((((((idx / 196608) % 2) * 196608) + (((idx / 1536) % 128) * 1536)) + (idx % 1536)) / 192) (idx / 1536) (((((idx / 196608) % 2) * 196608) + (((idx / 1536) % 128) * 1536)) + (idx % 1536))

def afterLoad (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r176_left" .bf16 [rows,1536] (FlatMatrixLoad.words leftPlan rows 1536 s)

private theorem loaded_axes (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    Axes rows cols (afterLoad rows s) := by
  constructor
  · simpa [afterLoad, State.setReg] using axes.rows
  · simpa [afterLoad, State.setReg] using axes.cols
  · simpa [afterLoad, State.setReg] using axes.lanes

private theorem loaded_words (rows : Nat) (s : State Word) :
    (afterLoad rows s).regs .bf16 [rows,1536] "r176_left" =
      some (FlatMatrixLoad.words leftPlan rows 1536 s) := by
  simp [afterLoad, State.setReg]

def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,1536]) (loaded : s.regs .bf16 [rows,1536] "r176_left" = some lhs) :
    {t : State Word // run (machine rest) (finishCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded]
  try rfl

private theorem finish_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,1536]) (loaded : s.regs .bf16 [rows,1536] "r176_left" = some lhs)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (right : 393216 ≤ caps "candidate_vto_copy_2")
    (out : 65536 ≤ caps "candidate_vmm_10") :
    Safety.traceSafeList (machine rest) caps (finishCode rows cols) s := by
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (machine rest) (matCode rows cols) s = some t} := by
  let later := finish rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
    (FlatMatrixLoad.words leftPlan rows 1536 s) (loaded_words rows s)
  refine ⟨later.val, ?_⟩
  rw [mat_split, run, FlatMatrixLoad.read (machine rest) leftPlan rows 1536 s axes.rows axes.lanes]
  change run (machine rest) (finishCode rows cols) (afterLoad rows s) = some later.val
  exact later.property

theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (left : 393216 ≤ caps "candidate_vcat_11") (right : 393216 ≤ caps "candidate_vto_copy_2")
    (out : 65536 ≤ caps "candidate_vmm_10") :
    Safety.traceSafeList (machine rest) caps (matCode rows cols) s := by
  rw [mat_split]
  apply Safety.traceSafeList_cons_of_step (t := afterLoad rows s)
  · exact FlatMatrixLoad.safe (machine rest) leftPlan rows 1536 s caps axes.rows axes.lanes
      (fun i => (left_address i).trans_le left)
  · exact FlatMatrixLoad.read (machine rest) leftPlan rows 1536 s axes.rows axes.lanes
  · exact finish_safe rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
      (FlatMatrixLoad.words leftPlan rows 1536 s) (loaded_words rows s) rh ch right out

theorem source :
    (code 256 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 895).take 8 := rfl

def address {rows cols : Nat} (i : TileIndex [rows, cols]) : Nat :=
  i.1.val * 256 + i.2.1.val

theorem injective (rows cols : Nat) (fit : cols ≤ 256) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

#axiomsClean prepare_safe
#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateMatrix.QueryHead
