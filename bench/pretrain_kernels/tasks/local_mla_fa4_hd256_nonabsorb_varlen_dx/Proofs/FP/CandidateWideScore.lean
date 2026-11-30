import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryScore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateWideScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateScoreWiden (Segment width offset size dest Widened)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)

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
  | .first => "candidate_vbmm_2"
  | .middle => "candidate_vbmm_4"
  | .last => "candidate_vbmm_6"

def area (seg : Segment) : Nat := width seg * width seg

def stride (seg : Segment) : Nat := width seg * 256

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

private def register : Segment → String
  | .first => "r68"
  | .middle => "r79"
  | .last => "r90"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r68" then []
  else ["_row", "_col", "_lane", "_left", "_right", "_value", "_group"].flatMap fun tail =>
    [("r68" ++ tail, stem ++ tail), (stem ++ tail, "r68" ++ tail)]

def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def code (seg : Segment) (rows cols : Nat) : ComputeKernel :=
  let n := width seg
  let pitch := stride seg
  let tile := area seg
  let query := dest seg Bool.true
  let key := dest seg Bool.false
  let output := result seg
  triton {
    r68_row = tl.arange($(rows))
    r68_col = tl.arange($(cols))
    r68_lane = tl.arange($(256))
    for r68_group in range($(8)) {
      r68_left = tl.load($(query) + (((((((r68_group % $(8)) * $(pitch)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) / $(pitch)) % $(8)) * $(pitch)) + ((((((r68_group % $(8)) * $(pitch)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) / $(256)) % $(n)) * $(256)) + ((((r68_group % $(8)) * $(pitch)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) % $(256))), dtype=tl.float32)
      r68_right = tl.load($(key) + (((((((r68_group % $(8)) * $(pitch)) + (r68_lane[:, None] * $(n)) + r68_col[None, :]) / $(pitch)) % $(8)) * $(pitch)) + (((((r68_group % $(8)) * $(pitch)) + (r68_lane[:, None] * $(n)) + r68_col[None, :]) % $(n)) * $(256)) + (((((r68_group % $(8)) * $(pitch)) + (r68_lane[:, None] * $(n)) + r68_col[None, :]) / $(n)) % $(256))), dtype=tl.float32)
      r68_value = tl.dot(r68_left, r68_right)
      r68_value = r68_value.to(tl.float32)
      tl.store($(output) + ((r68_group * $(tile)) + (r68_row[:, None] * $(n)) + r68_col[None, :]), r68_value)
    }
  }

abbrev chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 10)).take 4

theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (width seg) (width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

def axesCode (seg : Segment) (rows cols : Nat) := (code seg rows cols).surfaceBody.take 3

def groupCode (seg : Segment) (rows cols : Nat) : List ComputeStmt :=
  match ((code seg rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (seg : Segment) (rows cols : Nat) :
    (code seg rows cols).surfaceBody = axesCode seg rows cols ++
      [.forRangeDyn "r68_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode seg rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r68_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r68_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r68_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode seg rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest seg rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (backend rest) b (axesCode seg rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (backend rest) (groupCode seg rows cols) (s.setReg "r68_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName → Nat) (rowsFit : rows ≤ width seg) (colsFit : cols ≤ width seg)
    (groupFit : group < 8) (source0 : size seg ≤ b (dest seg Bool.true))
    (source1 : size seg ≤ b (dest seg Bool.false)) (out : 8 * area seg ≤ b (result seg)) :
    Safety.traceSafeList (backend rest) b (groupCode seg rows cols) (s.setReg "r68_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      cases seg <;> simp only [area, width] at * <;>
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      cases seg <;> simp only [area, stride, size, width] at * <;>
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      cases seg <;> simp only [area, stride, size, width] at * <;>
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem keep_axes (rest : Algebra Word) (seg : Segment) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest seg rows cols s group axes).val := by
  constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def address {rows cols : Nat} (seg : Segment) (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * area seg + i.1.val * width seg + i.2.1.val

theorem address_injective (seg : Segment) (rows cols group : Nat) (fit : cols ≤ width seg) :
    Function.Injective (@address rows cols seg group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  have row : x.1 = y.1 := Fin.ext (by cases seg <;> simp only [area, width] at * <;> omega)
  have col : x.2.1 = y.2.1 := Fin.ext (by cases seg <;> simp only [area, width] at * <;> omega)
  exact Prod.ext row (Prod.ext col (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (seg : Segment) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r ≠ result seg ∨ ∀ i : TileIndex [rows,cols], off≠address seg g i) :
    (group_run rest seg rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame (result seg) (address seg g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

#axiomsClean source
#axiomsClean prepare_safe
#axiomsClean group_safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateWideScore
