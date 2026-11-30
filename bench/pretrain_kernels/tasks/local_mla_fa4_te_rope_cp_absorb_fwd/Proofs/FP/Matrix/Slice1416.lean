import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1416

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At1416

def headRegion (reuse : Bool) : RegionName := if reuse then "candidate_vcat_14" else "candidate_vcat_10"
private def port_candidate_vto_copy_6 (reuse : Bool) : RegionName := "candidate_vto_copy_6"
private def port_candidate_vmm_27 (reuse : Bool) : RegionName := "candidate_vmm_27"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let headRegion := headRegion reuse
  let port_candidate_vto_copy_6 := port_candidate_vto_copy_6 reuse
  let port_candidate_vmm_27 := port_candidate_vmm_27 reuse
  triton {
    r262_row = tl.arange($(rows))
    r262_col = tl.arange($(cols))
    r262_lane = tl.arange($(1024))
    r262_left = tl.load($(headRegion) + ((((((r262_row[:, None] * $(1024)) + r262_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((((((((r262_row[:, None] * $(1024)) + r262_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r262_row[:, None] * $(1024)) + r262_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(128)) + (((((((r262_row[:, None] * $(1024)) + r262_lane[None, :]) / $(1024)) % $(128)) * $(1024)) + (((r262_row[:, None] * $(1024)) + r262_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r262_right = tl.load($(port_candidate_vto_copy_6) + (((r262_col[None, :] % $(512)) * $(1024)) + (r262_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r262_value = tl.dot(r262_left, r262_right)
    r262_value = r262_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_27) + ((r262_row[:, None] * $(512)) + r262_col[None, :]), r262_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 512 reuse).surfaceBody = slice (body reuse) 1416 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r262_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r262_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [1024] "r262_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Axes rows cols (prepare M rows cols reuse s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Safety.traceSafeList (model M) (limits reuse) (axesCode rows cols reuse) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++ workCode rows cols reuse := by
  exact (List.take_append_drop 3 _).symm

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 512) 
    (in0 : 131072 ≤ limits reuse (headRegion reuse)) (in1 : 524288 ≤ limits reuse (port_candidate_vto_copy_6 reuse)) (out : 65536 ≤ limits reuse (port_candidate_vmm_27 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) s := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1416 8) s t := by
  let p := prepare M 128 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 512 reuse s⟩
  have ready := prepared M 128 512 reuse s
  let t := work M 128 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

open VeriTile.Triton.FP.PermutePair (store16 plus16)

def JoinedHeads (reuse : Bool) (s : State Word) : Prop :=
  ∀ i : Fin 1024, s.mem (headRegion reuse) i.val = bf plus16

def outputAddress {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjective (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddress rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddress at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWords (rest : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
     (axes : Axes rows cols s) (rowsFit : rows≤128) (colsFit : cols≤512)
    (left : JoinedHeads reuse s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _=>bf plus16))
    (i : TileIndex [rows,cols]) (queryZero : i.1.val=0) :
    (work rest rows cols reuse s  axes).val.mem "candidate_vmm_27" (outputAddress  i)=bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_27" (outputAddress ) _ _ i (outputInjective rows cols  colsFit)]
  try dsimp only
  have a (l : Fin 1024) :
      (let x := i.1.val * 1024 + l.val
       (s.mem (headRegion reuse) (x/1024%128*1024+((x/1024%128*1024+l.val%1024)/128)%8*128+
         (x/1024%128*1024+l.val%1024)%128)).read .bf16) =
        store16 plus16 := by
    let x := i.1.val * 1024 + l.val
    change (s.mem (headRegion reuse) (x/1024%128*1024+((x/1024%128*1024+l.val%1024)/128)%8*128+
      (x/1024%128*1024+l.val%1024)%128)).read .bf16 = _
    have h := l.isLt
    have same : x/1024%128*1024+((x/1024%128*1024+l.val%1024)/128)%8*128+
        (x/1024%128*1024+l.val%1024)%128 = l.val := by dsimp only [x]; rw [queryZero]; omega
    rw [same,left l,read_bf]
  have b (l : Fin 1024) :
      (s.mem "candidate_vto_copy_6" (i.2.1.val%512*1024+l.val%1024)).read .bf16=store16 plus16 := by
    have lFit := l.isLt
    have coord := i.2.1.isLt
    rw [right _ (by omega),read_bf]
  apply zero_result rest
  intro l
  dsimp only
  erw [a l,b l]
  exact zero_product

attribute [local irreducible] prepare work in
theorem execute_zero (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (heads : JoinedHeads reuse s)
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 1416 8) s t ∧
      t.mem "candidate_vmm_27" 0 = bf plus16 := by
  let a := prepare rest 128 512 reuse s
  let axes := prepared rest 128 512 reuse s
  let t := work rest 128 512 reuse a.val axes
  have initial : Trace (model rest) (limits reuse) (axesCode 128 512 reuse) s a.val :=
    ⟨a.property, prepare_safe rest 128 512 reuse s⟩
  have later : Trace (model rest) (limits reuse) (workCode 128 512 reuse) a.val t.val :=
    ⟨t.property, work_safe rest 128 512 reuse a.val axes (by decide) (by decide)
      (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  have h : a.val.mem = s.mem := by unfold a prepare; rfl
  have data : JoinedHeads reuse a.val := by
    intro i
    rw [h]
    exact heads i
  have weight : MemoryAs a.val "candidate_vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i hi
    rw [h]
    exact weights i hi
  have origin := outputWords rest 128 512 reuse a.val axes (by decide) (by decide)
    data weight (0,0,PUnit.unit) rfl
  exact ⟨t.val, pin (pin (initial.concat later) (partition 128 512 reuse).symm) (exact_source reuse), origin⟩

#axiomsClean execute_zero

end At1416

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1416
