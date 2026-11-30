import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryScore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProducts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateScoreWiden (Segment width backwardOffset)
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

inductive Product where
  | response | query | key | value

open Product

def columns (seg : Segment) : Product → Nat
  | .response => width seg
  | .query | .key => 192
  | .value => 128

def depth (seg : Segment) : Product → Nat
  | .response => 128
  | _ => width seg

def area (seg : Segment) (p : Product) : Nat := width seg * columns seg p

def leftSize (seg : Segment) (p : Product) : Nat := width seg * depth seg p

def rightSize (seg : Segment) (p : Product) : Nat := depth seg p * columns seg p

private abbrev limits := BufferBounds.bounds

def left : Segment → Product → RegionName
  | .first, .response => "candidate_vto_copy_49"
  | .middle, .response => "candidate_vto_copy_57"
  | .last, .response => "candidate_vto_copy_65"
  | .first, .query => "candidate_vmul_29"
  | .middle, .query => "candidate_vmul_34"
  | .last, .query => "candidate_vmul_39"
  | .first, .key => "candidate_vmul_29"
  | .middle, .key => "candidate_vmul_34"
  | .last, .key => "candidate_vmul_39"
  | .first, .value => "candidate_vexp"
  | .middle, .value => "candidate_vexp_1"
  | .last, .value => "candidate_vexp_2"

def right : Segment → Product → RegionName
  | .first, .response => "candidate_vto_copy_48"
  | .middle, .response => "candidate_vto_copy_56"
  | .last, .response => "candidate_vto_copy_64"
  | .first, .query => "candidate_vto_copy_47"
  | .middle, .query => "candidate_vto_copy_55"
  | .last, .query => "candidate_vto_copy_63"
  | .first, .key => "candidate_vto_copy_46"
  | .middle, .key => "candidate_vto_copy_54"
  | .last, .key => "candidate_vto_copy_62"
  | .first, .value => "candidate_vto_copy_49"
  | .middle, .value => "candidate_vto_copy_57"
  | .last, .value => "candidate_vto_copy_65"

def result : Segment → Product → RegionName
  | .first, .response => "candidate_vbmm_14"
  | .middle, .response => "candidate_vbmm_19"
  | .last, .response => "candidate_vbmm_24"
  | .first, .query => "candidate_vbmm_15"
  | .middle, .query => "candidate_vbmm_20"
  | .last, .query => "candidate_vbmm_25"
  | .first, .key => "candidate_vbmm_16"
  | .middle, .key => "candidate_vbmm_21"
  | .last, .key => "candidate_vbmm_26"
  | .first, .value => "candidate_vbmm_17"
  | .middle, .value => "candidate_vbmm_22"
  | .last, .value => "candidate_vbmm_27"

private def register : Segment → Product → String
  | .first, .response => "r120"
  | .middle, .response => "r146"
  | .last, .response => "r172"
  | .first, .query => "r123"
  | .middle, .query => "r149"
  | .last, .query => "r175"
  | .first, .key => "r126"
  | .middle, .key => "r152"
  | .last, .key => "r178"
  | .first, .value => "r129"
  | .middle, .value => "r155"
  | .last, .value => "r181"

private def swaps (seg : Segment) (p : Product) : List (RegName × RegName) :=
  let stem := register seg p
  if stem = "r123" then []
  else ["_row", "_col", "_lane", "_left", "_right", "_value", "_group"].flatMap fun tail =>
    [("r123" ++ tail, stem ++ tail), (stem ++ tail, "r123" ++ tail)]

def names (seg : Segment) (p : Product) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg p)
      (by cases seg <;> cases p <;> decide +kernel) (by cases seg <;> cases p <;> decide +kernel)
      (by cases seg <;> cases p <;> decide +kernel) (by cases seg <;> cases p <;> decide +kernel), Equiv.refl _⟩

def code (seg : Segment) (p : Product) (rows cols : Nat) : ComputeKernel :=
  let n := width seg
  let c := columns seg p
  let k := depth seg p
  let aa := leftSize seg p
  let bb := rightSize seg p
  let cc := area seg p
  let a := left seg p
  let b := right seg p
  let out := result seg p
  match p with
  | .response => triton {
      r123_row = tl.arange($(rows))
      r123_col = tl.arange($(cols))
      r123_lane = tl.arange($(k))
      for r123_group in range($(8)) {
        r123_left = tl.load($(a) + (((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(k)) + r123_lane[None, :]) / $(aa)) % $(8)) * $(aa)) + ((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(k)) + r123_lane[None, :]) / $(k)) % $(n)) * $(k)) + ((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(k)) + r123_lane[None, :]) % $(k))), dtype=tl.float32)
        r123_right = tl.load($(b) + (((((((r123_group % $(8)) * $(aa)) + (r123_lane[:, None] * $(n)) + r123_col[None, :]) / $(aa)) % $(8)) * $(aa)) + (((((r123_group % $(8)) * $(aa)) + (r123_lane[:, None] * $(n)) + r123_col[None, :]) % $(n)) * $(k)) + (((((r123_group % $(8)) * $(aa)) + (r123_lane[:, None] * $(n)) + r123_col[None, :]) / $(n)) % $(k))), dtype=tl.float32)
        r123_value = tl.dot(r123_left, r123_right)
        r123_value = r123_value.to(tl.float32)
        tl.store($(out) + ((r123_group * $(cc)) + (r123_row[:, None] * $(c)) + r123_col[None, :]), r123_value)
      }
    }
  | .query => triton {
      r123_row = tl.arange($(rows))
      r123_col = tl.arange($(cols))
      r123_lane = tl.arange($(k))
      for r123_group in range($(8)) {
        r123_left = tl.load($(a) + (((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(aa)) % $(8)) * $(aa)) + ((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(n)) % $(n)) * $(n)) + ((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) % $(n))), dtype=tl.float32)
        r123_right = tl.load($(b) + (((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(bb)) % $(8)) * $(bb)) + ((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(c)) % $(n)) * $(c)) + ((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) % $(c))), dtype=tl.float32)
        r123_value = tl.dot(r123_left, r123_right)
        r123_value = r123_value.to(tl.float32)
        tl.store($(out) + ((r123_group * $(cc)) + (r123_row[:, None] * $(c)) + r123_col[None, :]), r123_value)
      }
    }
  | .key => triton {
      r123_row = tl.arange($(rows))
      r123_col = tl.arange($(cols))
      r123_lane = tl.arange($(k))
      for r123_group in range($(8)) {
        r123_left = tl.load($(a) + (((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(aa)) % $(8)) * $(aa)) + (((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) % $(n)) * $(n)) + (((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(n)) % $(n))), dtype=tl.float32)
        r123_right = tl.load($(b) + (((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(bb)) % $(8)) * $(bb)) + ((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(c)) % $(n)) * $(c)) + ((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) % $(c))), dtype=tl.float32)
        r123_value = tl.dot(r123_left, r123_right)
        r123_value = r123_value.to(tl.float32)
        tl.store($(out) + ((r123_group * $(cc)) + (r123_row[:, None] * $(c)) + r123_col[None, :]), r123_value)
      }
    }
  | .value => triton {
      r123_row = tl.arange($(rows))
      r123_col = tl.arange($(cols))
      r123_lane = tl.arange($(k))
      for r123_group in range($(8)) {
        r123_left = tl.load($(a) + (((((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(aa)) % $(8)) * $(aa)) + (((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) % $(n)) * $(n)) + (((((r123_group % $(8)) * $(aa)) + (r123_row[:, None] * $(n)) + r123_lane[None, :]) / $(n)) % $(n))), dtype=tl.float32)
        r123_right = tl.load($(b) + (((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(bb)) % $(8)) * $(bb)) + ((((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) / $(c)) % $(n)) * $(c)) + ((((r123_group % $(8)) * $(bb)) + (r123_lane[:, None] * $(c)) + r123_col[None, :]) % $(c))), dtype=tl.float32)
        r123_value = tl.dot(r123_left, r123_right)
        r123_value = r123_value.to(tl.float32)
        tl.store($(out) + ((r123_group * $(cc)) + (r123_row[:, None] * $(c)) + r123_col[None, :]), r123_value)
      }
    }

private def relative : Product → Nat
  | .response => 72
  | .query => 86
  | .key => 100
  | .value => 114

abbrev chunk (seg : Segment) (p : Product) :=
  (Kernels.candidate.surfaceBody.drop (backwardOffset seg + relative p)).take 4

theorem source (seg : Segment) (p : Product) :
    ProgramCorrespondence (names seg p) (code seg p (width seg) (columns seg p)).surfaceBody (chunk seg p) := by
  cases seg <;> cases p <;> prove_gradient_correspondence

def axesCode (seg : Segment) (p : Product) (rows cols : Nat) := (code seg p rows cols).surfaceBody.take 3

def groupCode (seg : Segment) (p : Product) (rows cols : Nat) : List ComputeStmt :=
  match ((code seg p rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (seg : Segment) (p : Product) (rows cols : Nat) :
    (code seg p rows cols).surfaceBody = axesCode seg p rows cols ++
      [.forRangeDyn "r123_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode seg p rows cols)] := by cases p <;> rfl

structure Axes (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r123_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r123_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [depth seg p] "r123_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode seg p rows cols) s=some t} := by
  cases p
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
    try rfl

theorem axes_ready (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) :
    Axes seg p rows cols (prepare rest seg p rows cols s).val := by
  cases p <;> constructor <;> simp [prepare, State.setReg]

theorem prepare_safe (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (backend rest) b (axesCode seg p rows cols) s := by
  cases p
  all_goals
    simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg p rows cols s) :
    {t : State Word // run (backend rest) (groupCode seg p rows cols) (s.setReg "r123_group" .nat [] (fun _=>group))=some t} := by
  cases p
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
      State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
      integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
    try rfl

theorem group_safe (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg p rows cols s)
    (b : RegionName → Nat) (rowsFit : rows ≤ width seg) (colsFit : cols ≤ columns seg p)
    (groupFit : group < 8) (source0 : 8 * leftSize seg p ≤ b (left seg p))
    (source1 : 8 * rightSize seg p ≤ b (right seg p)) (out : 8 * area seg p ≤ b (result seg p)) :
    Safety.traceSafeList (backend rest) b (groupCode seg p rows cols) (s.setReg "r123_group" .nat [] (fun _=>group)) := by
  cases p
  all_goals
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
        cases seg <;> simp only [area, columns, width, leftSize, rightSize, depth] at * <;>
        first
        | omega
        | split <;> omega
        | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ source0
        cases seg <;> simp only [area, columns, width, leftSize, rightSize, depth] at * <;>
        first
        | omega
        | split <;> omega
        | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ source1
        cases seg <;> simp only [area, columns, width, leftSize, rightSize, depth] at * <;>
        first
        | omega
        | split <;> omega
        | simp only [Int.tmod_def] <;> split <;> omega

theorem keep_axes (rest : Algebra Word) (seg : Segment) (p : Product) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes seg p rows cols s) :
    Axes seg p rows cols (group_run rest seg p rows cols s group axes).val := by
  cases p <;> constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def address {rows cols : Nat} (seg : Segment) (p : Product) (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * area seg p + i.1.val * columns seg p + i.2.1.val

theorem address_injective (seg : Segment) (p : Product) (rows cols group : Nat) (fit : cols ≤ columns seg p) :
    Function.Injective (@address rows cols seg p group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  have row : x.1 = y.1 := Fin.ext (by cases seg <;> cases p <;> simp only [area, columns, width, leftSize, rightSize, depth] at * <;> omega)
  have col : x.2.1 = y.2.1 := Fin.ext (by cases seg <;> cases p <;> simp only [area, columns, width, leftSize, rightSize, depth] at * <;> omega)
  exact Prod.ext row (Prod.ext col (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (seg : Segment) (p : Product) (s : State Word)
    (g : Nat) (axes : Axes seg p rows cols s) (r : RegionName) (off : Nat)
    (outside : r ≠ result seg p ∨ ∀ i : TileIndex [rows,cols], off≠address seg p g i) :
    (group_run rest seg p rows cols s g axes).val.mem r off=s.mem r off := by
  cases p
  all_goals
    simp only [group_run]
    exact State.scatter_frame _ (address seg _ g) _ _ r off
      (outside.imp_right fun h i _ => h i) _

#axiomsClean source
#axiomsClean prepare_safe
#axiomsClean group_safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProducts
