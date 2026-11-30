import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At1045

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At1045

private def port_candidate_vcat_35  : RegionName := "candidate_vcat_35"
private def port_candidate_vto_copy_6  : RegionName := "candidate_vto_copy_6"
private def port_candidate_vmm_3  : RegionName := "candidate_vmm_3"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vcat_35 := port_candidate_vcat_35
  let port_candidate_vto_copy_6 := port_candidate_vto_copy_6
  let port_candidate_vmm_3 := port_candidate_vmm_3
  triton {
    r209_row = tl.arange($(rows))
    r209_col = tl.arange($(cols))
    r209_lane = tl.arange($(1024))
    r209_left = tl.load($(port_candidate_vcat_35) + ((((((r209_row[:, None] * $(1024)) + r209_lane[None, :]) / $(1024)) % $(288)) * $(1024)) + (((((((((r209_row[:, None] * $(1024)) + r209_lane[None, :]) / $(1024)) % $(288)) * $(1024)) + (((r209_row[:, None] * $(1024)) + r209_lane[None, :]) % $(1024))) / $(128)) % $(8)) * $(128)) + (((((((r209_row[:, None] * $(1024)) + r209_lane[None, :]) / $(1024)) % $(288)) * $(1024)) + (((r209_row[:, None] * $(1024)) + r209_lane[None, :]) % $(1024))) % $(128))), dtype=tl.bfloat16)
    r209_right = tl.load($(port_candidate_vto_copy_6) + (((r209_col[None, :] % $(512)) * $(1024)) + (r209_lane[:, None] % $(1024))), dtype=tl.bfloat16)
    r209_value = tl.dot(r209_left, r209_right)
    r209_value = r209_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_3) + ((r209_row[:, None] * $(512)) + r209_col[None, :]), r209_value)
  }

private theorem exact_source  : (code 288 512).surfaceBody = slice body 1045 8 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r209_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r209_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [1024] "r209_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++ workCode rows cols := by
  exact (List.take_append_drop 3 _).symm

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 288) (colsFit : cols ≤ 512) 
    (in0 : 294912 ≤ limits (port_candidate_vcat_35)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_6)) (out : 147456 ≤ limits (port_candidate_vmm_3)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) s := by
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
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 1045 8) s t := by
  let p := prepare M 288 512 s
  have initial : Trace (model M) limits (axesCode 288 512) s p.val :=
    ⟨p.property, prepare_safe M 288 512 s⟩
  have ready := prepared M 288 512 s
  let t := work M 288 512 p.val ready
  have traced : Trace (model M) limits (workCode 288 512) p.val t.val :=
    ⟨t.property, work_safe M 288 512 p.val ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 288 512).symm) (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_cp_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 plus16)

open VeriTile.Triton.FP.PermutePair (store16 plus16)

def JoinedHeads (s : State Word) : Prop :=
  ∀ i : Fin 1024, s.mem "candidate_vcat_35" (196608 + i.val) = bf plus16

def outputAddress {rows cols : Nat}  (i : TileIndex [rows,cols]) : Nat :=
   i.1.val*512+i.2.1.val

theorem outputInjective (rows cols : Nat)  (fit : cols≤512) :
    Function.Injective (@outputAddress rows cols ) := by
  intro x y same
  have xFit := x.2.1.isLt
  have yFit := y.2.1.isLt
  unfold outputAddress at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem outputWords (rest : Algebra Word) (rows cols : Nat) (s : State Word)
     (axes : Axes rows cols s) (rowsFit : rows≤288) (colsFit : cols≤512)
    (left : JoinedHeads s) (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _=>bf plus16))
    (i : TileIndex [rows,cols]) (queryZero : i.1.val=192) :
    (work rest rows cols s  axes).val.mem "candidate_vmm_3" (outputAddress  i)=bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_3" (outputAddress ) _ _ i (outputInjective rows cols  colsFit)]
  try dsimp only
  have a (l : Fin 1024) :
      (let x := i.1.val * 1024 + l.val
       (s.mem "candidate_vcat_35" (x/1024%288*1024+((x/1024%288*1024+l.val%1024)/128)%8*128+
         (x/1024%288*1024+l.val%1024)%128)).read .bf16) =
        store16 plus16 := by
    let x := i.1.val * 1024 + l.val
    change (s.mem "candidate_vcat_35" (x/1024%288*1024+((x/1024%288*1024+l.val%1024)/128)%8*128+
      (x/1024%288*1024+l.val%1024)%128)).read .bf16 = _
    have h := l.isLt
    have same : x/1024%288*1024+((x/1024%288*1024+l.val%1024)/128)%8*128+
        (x/1024%288*1024+l.val%1024)%128 = 196608 + l.val := by dsimp only [x]; rw [queryZero]; omega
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
theorem execute_zero (rest : Algebra Word) (s : State Word)
    (heads : JoinedHeads s)
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (slice body 1045 8) s t ∧
      t.mem "candidate_vmm_3" 98304 = bf plus16 := by
  let a := prepare rest 288 512 s
  let axes := prepared rest 288 512 s
  let t := work rest 288 512 a.val axes
  have initial : Trace (model rest) limits (axesCode 288 512) s a.val :=
    ⟨a.property, prepare_safe rest 288 512 s⟩
  have later : Trace (model rest) limits (workCode 288 512) a.val t.val :=
    ⟨t.property, work_safe rest 288 512 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have h : a.val.mem = s.mem := by unfold a prepare; rfl
  have data : JoinedHeads a.val := by
    intro i
    rw [h]
    exact heads i
  have weight : MemoryAs a.val "candidate_vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i hi
    rw [h]
    exact weights i hi
  have origin := outputWords rest 288 512 a.val axes (by decide) (by decide)
    data weight (⟨192,by decide⟩,⟨0,by decide⟩,PUnit.unit) rfl
  have addr : outputAddress (rows := 288) (cols := 512) (⟨192,by decide⟩,⟨0,by decide⟩,PUnit.unit) = 98304 := by norm_num [outputAddress]
  rw [addr] at origin
  exact ⟨t.val, pin (pin (initial.concat later) (partition 288 512).symm) (exact_source), origin⟩

#axiomsClean execute_zero

end At1045

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At1045
