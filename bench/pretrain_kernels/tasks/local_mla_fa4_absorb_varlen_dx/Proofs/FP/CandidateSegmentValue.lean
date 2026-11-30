import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryScore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentValue

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateScoreWiden (Segment width offset start)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)


noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def result : Segment → RegionName
  | .first => "candidate_vbmm_8"
  | .middle => "candidate_vbmm_10"
  | .last => "candidate_vbmm_12"

def area (seg : Segment) : Nat := width seg * 128



private abbrev limits := BufferBounds.bounds

private def register : Segment → String
  | .first => "r77"
  | .middle => "r89"
  | .last => "r101"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r77" then []
  else ["_row", "_col", "_lane", "_left", "_right", "_value", "_group"].flatMap fun tail =>
    [("r77" ++ tail, stem ++ tail), (stem ++ tail, "r77" ++ tail)]

def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def code (seg : Segment) (rows cols : Nat) : ComputeKernel :=
  let inner := width seg
  let weightSize := width seg * width seg
  let valueSize := area seg
  let weights := ScoreNormalization.Narrow.target seg
  let value : RegionName := "candidate_vbmm_6"
  let output := result seg
  let inputOffset := start seg * 1024
  if start seg = 0 then triton {
    r77_row = tl.arange($(rows))
    r77_col = tl.arange($(cols))
    r77_lane = tl.arange($(inner))
    for r77_group in range($(8)) {
      r77_left = tl.load($(weights) + (((((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) / $(weightSize)) % $(8)) * $(weightSize)) + ((((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) / $(inner)) % $(inner)) * $(inner)) + ((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) % $(inner))), dtype=tl.bfloat16)
      r77_right = tl.load($(value) + (((((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(128)) % $(inner)) * $(1024)) + ((((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(valueSize)) % $(8)) * $(128)) + ((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r77_value = tl.dot(r77_left, r77_right)
      r77_value = r77_value.to(tl.bfloat16)
      tl.store($(output) + ((r77_group * $(valueSize)) + (r77_row[:, None] * $(128)) + r77_col[None, :]), r77_value)
    }
  } else triton {
    r77_row = tl.arange($(rows))
    r77_col = tl.arange($(cols))
    r77_lane = tl.arange($(inner))
    for r77_group in range($(8)) {
      r77_left = tl.load($(weights) + (((((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) / $(weightSize)) % $(8)) * $(weightSize)) + ((((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) / $(inner)) % $(inner)) * $(inner)) + ((((r77_group % $(8)) * $(weightSize)) + (r77_row[:, None] * $(inner)) + r77_lane[None, :]) % $(inner))), dtype=tl.bfloat16)
      r77_right = tl.load($(value) + (((((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(128)) % $(inner)) * $(1024)) + ((((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(valueSize)) % $(8)) * $(128)) + ((((r77_group % $(8)) * $(valueSize)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) % $(128)) + $(inputOffset)), dtype=tl.bfloat16)
      r77_value = tl.dot(r77_left, r77_right)
      r77_value = r77_value.to(tl.bfloat16)
      tl.store($(output) + ((r77_group * $(valueSize)) + (r77_row[:, None] * $(128)) + r77_col[None, :]), r77_value)
    }
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (offset seg + 52)).take 4

theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (width seg) 128).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

def axesCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.take 3

def groupCode (seg : Segment) (rows cols : Nat) : List ComputeStmt :=
  match ((code seg rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (seg : Segment) (rows cols : Nat) :
    (code seg rows cols).surfaceBody = axesCode seg rows cols ++
      [.forRangeDyn "r77_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode seg rows cols)] := by
  cases seg <;> rfl

structure Axes (seg : Segment) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r77_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r77_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [width seg] "r77_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode seg rows cols) s=some t} := by
  cases seg
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [axesCode,code, start, ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
    try rfl

theorem axes_ready (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    Axes seg rows cols (prepare rest seg rows cols s).val := by
  cases seg <;> constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (backend rest) b (axesCode seg rows cols) s := by
  cases seg
  all_goals
    simp [axesCode,code, start, ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg rows cols s) :
    {t : State Word // run (backend rest) (groupCode seg rows cols) (s.setReg "r77_group" .nat [] (fun _=>group))=some t} := by
  cases seg
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [groupCode,code, start, ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
    try rfl

theorem group_safe (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg rows cols s)
    (b : RegionName → Nat) (rowsFit : rows ≤ width seg) (colsFit : cols ≤ 128)
    (groupFit : group < 8) (source0 : 8 * width seg * width seg ≤ b (ScoreNormalization.Narrow.target seg))
    (source1 : 131072 ≤ b "candidate_vbmm_6") (out : 8 * area seg ≤ b (result seg)) :
    Safety.traceSafeList (backend rest) b (groupCode seg rows cols) (s.setReg "r77_group" .nat [] (fun _=>group)) := by
  cases seg
  all_goals
    simp [groupCode,code, start, ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]

  all_goals repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      simp only [area, width] at *

      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      simp only [area, width, start] at *

      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      simp only [area, width, start] at *

      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem keep_axes (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg rows cols s) :
    Axes seg rows cols (group_run rest seg rows cols s group axes).val := by
  cases seg <;> constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def address {rows cols : Nat} (seg : Segment) (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * area seg + i.1.val * 128 + i.2.1.val

theorem address_injective (seg : Segment) (rows cols group : Nat) (fit : cols ≤ 128) :
    Function.Injective (@address rows cols seg group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  have row : x.1 = y.1 := Fin.ext (by cases seg <;> simp only [area, width] at * <;> omega)
  have col : x.2.1 = y.2.1 := Fin.ext (by cases seg <;> simp only [area, width] at * <;> omega)
  exact Prod.ext row (Prod.ext col (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (seg : Segment) (s : State Word)
    (g : Nat) (axes : Axes seg rows cols s) (r : RegionName) (off : Nat)
    (outside : r ≠ result seg ∨ ∀ i : TileIndex [rows,cols], off≠address seg g i) :
    (group_run rest seg rows cols s g axes).val.mem r off=s.mem r off := by
  cases seg <;> simp only [group_run]
  all_goals
    exact State.scatter_frame _ _ _ _ r off
      (outside.imp_right fun h i _ => h i) _

#axiomsClean source
#axiomsClean prepare_safe
#axiomsClean group_safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentValue
