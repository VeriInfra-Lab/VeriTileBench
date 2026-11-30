import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.FirstPanel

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


namespace At363

private def port_candidate_vmm_1 (reuse : Bool) : RegionName := "candidate_vmm_1"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_2 (reuse : Bool) : RegionName := "candidate_vbmm_2"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_2 := port_candidate_vbmm_2 reuse
  triton {
    r69_row = tl.arange($(rows))
    r69_col = tl.arange($(cols))
    r69_lane = tl.arange($(128))
    for r69_group in range($(8)) {
      r69_left = tl.load($(port_candidate_vmm_1) + (((((((r69_group % $(8)) * $(4096)) + (r69_row[:, None] * $(128)) + r69_lane[None, :]) / $(128)) % $(32)) * $(1536)) + ((((((r69_group % $(8)) * $(4096)) + (r69_row[:, None] * $(128)) + r69_lane[None, :]) / $(4096)) % $(8)) * $(192)) + ((((r69_group % $(8)) * $(4096)) + (r69_row[:, None] * $(128)) + r69_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r69_right = tl.load($(port_candidate_vto_copy_5) + (((((((r69_group % $(8)) * $(65536)) + (r69_lane[:, None] * $(512)) + r69_col[None, :]) / $(65536)) % $(8)) * $(131072)) + ((((((r69_group % $(8)) * $(65536)) + (r69_lane[:, None] * $(512)) + r69_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r69_group % $(8)) * $(65536)) + (r69_lane[:, None] * $(512)) + r69_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r69_value = tl.dot(r69_left, r69_right)
      r69_value = r69_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_2) + ((r69_group * $(16384)) + (r69_row[:, None] * $(512)) + r69_col[None, :]), r69_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 363 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r69_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r69_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [128] "r69_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r69_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r69_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512) (groupFits : group < 8)
    (in0 : 196608 ≤ limits reuse (port_candidate_vmm_1 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 131072 ≤ limits reuse (port_candidate_vbmm_2 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols reuse s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 363 4) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 512 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 512 reuse) (seed g u) t ∧ Axes 32 512 t := by
    let t := work M 32 512 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 512 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 512 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r69_group"
    (workCode 32 512 reuse) 8 (fun _ u => Axes 32 512 u) advance 0 (by decide) p.val
    (prepared M 32 512 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 512 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 plus16)

theorem address_injective (rows cols : Nat) (group : Nat) (fit : cols≤512) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*16384+ j.1.val*512+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*16384+ r.val*512+c.val=group*16384+ r'.val*512+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

private theorem query_address (group r l : Nat) (groupFit : group < 8) (rowFit : r < 32)
    (laneFit : l < 128) :
    ((group % 8 * 4096 + r * 128 + l) / 128 % 32 * 1536 +
        (group % 8 * 4096 + r * 128 + l) / 4096 % 8 * 192 +
        (group % 8 * 4096 + r * 128 + l) % 128) = r * 1536 + group * 192 + l := by
  omega

private theorem weight_address (group l c : Nat) (groupFit : group < 8) (laneFit : l < 128)
    (columnFit : c < 512) :
    ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512) = group * 131072 + l * 512 + c := by
  omega

theorem word_at (rest : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (group : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512)
    (groupFit : group < 8)
    (inputs : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows,cols]) :
    (work rest rows cols reuse s group axes).val.mem "candidate_vbmm_2"
        (group * 16384 + i.1.val * 512 + i.2.1.val) =
      bf (DotWords.absorbed (decide (i.2.1.val = 0))) := by
  simp only [work]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm_2"
    (fun j => group * 16384 + j.1.val * 512 + j.2.1.val) _ _ i (address_injective rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have hr : r < 32 := i.1.isLt.trans_le rowsFit
  have hc : c < 512 := i.2.1.isLt.trans_le colsFit
  have lhs (lane : Fin 128) :
      (let l := lane.val
       let a := group % 8 * 4096 + r * 128 + l
       (s.mem "candidate_vmm_1" (a / 128 % 32 * 1536 + a / 4096 % 8 * 192 + a % 128)).read .bf16) =
        store16 (headLane Bool.true (decide (lane.val = 0))) := by
    dsimp only
    rw [query_address group r lane.val groupFit hr lane.isLt]
    rw [inputs _ (by omega), read_bf]
    rw [show (r * 1536 + group * 192 + lane.val) % 192 = lane.val by omega]
  have rhs (lane : Fin 128) :
      (let l := lane.val; (s.mem "candidate_vto_copy_5" ((group%8*65536+l*512+c)/65536%8*131072+(group%8*65536+l*512+c)/512%128*512+(group%8*65536+l*512+c)%512)).read .bf16) =
        store16 (DotWords.keyWeight (decide (c = 0 ∧ lane.val = 0))) := by
    dsimp only
    rw [weight_address group lane.val c groupFit lane.isLt hc]
    rw [weights _ (by omega), read_bf]
    have select : ((group * 131072 + lane.val * 512 + c) / 512 % 256 = 0 ∧
      (group * 131072 + lane.val * 512 + c) % 512 = 0) ↔ c = 0 ∧ lane.val = 0 := by omega
    by_cases h : c = 0 ∧ lane.val = 0
    · rw [if_pos (select.mpr h), decide_eq_true h]
      rfl
    · rw [if_neg (fun known => h (select.mp known)), decide_eq_false h]
      rfl
  apply DotWords.absorbed_query rest (show 0 < 128 by decide) _ _ _
  · simpa [r,headLane] using lhs (0 : Fin 128)
  · simpa [c] using rhs (0 : Fin 128)
  · intro lane nonzero
    simpa [r,headLane,nonzero] using lhs lane
  · intro lane nonzero
    simpa [c,DotWords.keyWeight,nonzero] using rhs lane

private def writeAddress (group : Nat) (i : TileIndex [32,512]) :=
  group * 16384 + i.1.val * 512 + i.2.1.val

private theorem frame (rest : Algebra Word) (s : State Word)
    (reuse : Bool) (group : Nat) (axes : Axes 32 512 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_2" ∨ ∀ i : TileIndex [32,512], off ≠ writeAddress group i) :
    (work rest 32 512 reuse s group axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_2" (writeAddress group) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def outputWord (off : Nat) : Cell Word := bf (DotWords.absorbed (decide (off % 512 = 0)))

private structure Progress (s : State Word) (group : Nat) (a : State Word) : Prop where
  axes : Axes 32 512 a
  data : MemoryAs a "candidate_vbmm_2" (group * 16384) outputWord
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_2" ∨ 131072 ≤ off → a.mem r off = s.mem r off

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    (prepare rest rows cols reuse s).val.mem = s.mem := by
  unfold prepare
  rfl

attribute [local irreducible] prepare work in
theorem execute_formed (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (queries : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 363 4) s t ∧
      MemoryAs t "candidate_vbmm_2" 131072 outputWord ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_2" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 32 512 reuse s
  have first : Trace (model rest) (limits reuse) (axesCode 32 512 reuse) s a.val :=
    ⟨a.property, prepare_safe rest 32 512 reuse s⟩
  have same : a.val.mem = s.mem := prepare_memory rest 32 512 reuse s
  have start : Progress s 0 a.val :=
    ⟨prepared rest 32 512 reuse s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (valid : Progress s g p) :
      ∃ t, Trace (model rest) (limits reuse) (workCode 32 512 reuse)
        (p.setReg "r69_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := work rest 32 512 reuse p g valid.axes
    have step : Trace (model rest) (limits reuse) (workCode 32 512 reuse)
        (p.setReg "r69_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, work_safe rest 32 512 reuse p g valid.axes
        (Nat.le_refl _) (Nat.le_refl _) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
    have left := memory_preserve valid.frame (by decide : ("candidate_vmm_1" : RegionName) ≠ "candidate_vbmm_2") queries
    have right := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_2") weights
    refine ⟨t.val,step,keep_axes rest 32 512 reuse p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off < g * 16384
      · have away (i : TileIndex [32,512]) : off ≠ writeAddress g i := by
          unfold writeAddress
          omega
        exact (frame rest p reuse g valid.axes "candidate_vbmm_2" off (Or.inr away)).trans
          (valid.data off previous)
      · let localOffset := off - g * 16384
        have fits : localOffset < 16384 := by unfold localOffset; omega
        let i := FP.DenseTile.matrixIndex 32 512 localOffset fits
        have rowColumn : i.1.val * 512 + i.2.1.val = localOffset := by
          simpa only [i,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
            using FP.DenseTile.matrixIndex_offset 32 512 localOffset fits
        have offset : writeAddress g i = off := by unfold writeAddress; unfold localOffset at rowColumn; omega
        have lane : off % 512 = i.2.1.val := by
          have hc := i.2.1.isLt
          unfold writeAddress at offset
          omega
        rw [outputWord, lane, ← offset]
        exact word_at rest 32 512 reuse p g valid.axes (Nat.le_refl _) (Nat.le_refl _) live left right i
    · intro r off outside
      have away : r ≠ "candidate_vbmm_2" ∨ ∀ i : TileIndex [32,512], off ≠ writeAddress g i := by
        refine outside.imp_right (fun far i => ?_)
        have row := i.1.isLt
        have col := i.2.1.isLt
        unfold writeAddress
        omega
      exact (frame rest p reuse g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t, ran, safe, finished⟩ := RankLoop.range_checked (model rest) (limits reuse)
    "r69_group" (workCode 32 512 reuse) 8 (Progress s) advance 0 (by decide) a.val start
  have combined := pin (first.concat (Trace.rangeStmt ran safe)) (partition 32 512 reuse).symm
  exact ⟨t, pin combined (exact_source reuse), finished.data, finished.frame⟩

#axiomsClean word_at
#axiomsClean execute_formed

end At363

namespace At377

private def port_candidate_vto_copy_29 (reuse : Bool) : RegionName := "candidate_vto_copy_29"
private def port_candidate_vto_copy_30 (reuse : Bool) : RegionName := "candidate_vto_copy_30"
private def port_candidate_vbmm_3 (reuse : Bool) : RegionName := "candidate_vbmm_3"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_29 := port_candidate_vto_copy_29 reuse
  let port_candidate_vto_copy_30 := port_candidate_vto_copy_30 reuse
  let port_candidate_vbmm_3 := port_candidate_vbmm_3 reuse
  triton {
    r72_row = tl.arange($(rows))
    r72_col = tl.arange($(cols))
    r72_lane = tl.arange($(64))
    for r72_group in range($(8)) {
      r72_left = tl.load($(port_candidate_vto_copy_29) + (((((((r72_group % $(8)) * $(768)) + (r72_row[:, None] * $(64)) + r72_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r72_group % $(8)) * $(768)) + (r72_row[:, None] * $(64)) + r72_lane[None, :]) / $(64)) % $(12)) * $(64)) + ((((r72_group % $(8)) * $(768)) + (r72_row[:, None] * $(64)) + r72_lane[None, :]) % $(64))), dtype=tl.float32)
      r72_right = tl.load($(port_candidate_vto_copy_30) + ((((((r72_group % $(8)) * $(768)) + (r72_lane[:, None] * $(12)) + r72_col[None, :]) % $(12)) * $(64)) + (((((r72_group % $(8)) * $(768)) + (r72_lane[:, None] * $(12)) + r72_col[None, :]) / $(12)) % $(64))), dtype=tl.float32)
      r72_value = tl.dot(r72_left, r72_right)
      r72_value = r72_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_3) + ((r72_group * $(144)) + (r72_row[:, None] * $(12)) + r72_col[None, :]), r72_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 12 12 reuse).surfaceBody = slice (body reuse) 377 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r72_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r72_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r72_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r72_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r72_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 12) (groupFits : group < 8)
    (in0 : 6144 ≤ limits reuse (port_candidate_vto_copy_29 reuse)) (in1 : 768 ≤ limits reuse (port_candidate_vto_copy_30 reuse)) (out : 1152 ≤ limits reuse (port_candidate_vbmm_3 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols reuse s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 377 4) s t := by
  let p := prepare M 12 12 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 12 12 reuse) s p.val :=
    ⟨p.property, prepare_safe M 12 12 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 12 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 12 12 reuse) (seed g u) t ∧ Axes 12 12 t := by
    let t := work M 12 12 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 12 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 12 12 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r72_group"
    (workCode 12 12 reuse) 8 (fun _ u => Axes 12 12 u) advance 0 (by decide) p.val
    (prepared M 12 12 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 12 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

def QueryOrigin (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 64), ∃ sign,
    s.mem "candidate_vto_copy_29" (g.val * 768 + i.val) = fp (FP.round .fp32 .ieeeValue 0 sign)

def KeyOrigin (s : State Word) : Prop :=
  ∀ i : Fin 64, ∃ sign,
    s.mem "candidate_vto_copy_30" i.val = fp (FP.round .fp32 .ieeeValue 0 sign)

def address {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*12+i.2.1.val

theorem address_injective (rows cols stride group : Nat) (fit : cols≤12) :
    Function.Injective (@address rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address 144 g i) :
    (work rest rows cols reuse s g axes).val.mem r off=s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_3" (address 144 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private theorem score_at (M : Algebra Word) (s : State Word) (rows cols : Nat) (reuse : Bool) (g : Fin 8)
    (axes : Axes rows cols s) (fit : cols ≤ 12)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols reuse s g.val axes).val.mem "candidate_vbmm_3"
      (address 144 g.val i) = fp zero32 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_3" (address 144 g.val) _ _ i
    (address_injective rows cols 144 g.val fit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  have lhs (lane : Fin 64) :
      (let flat := g.val % 8 * 768 + i.1.val * 64 + lane.val
       (s.mem "candidate_vto_copy_29"
        (flat / 768 % 8 * 768 + flat / 64 % 12 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 768 + i.1.val * 64 + lane.val
    have groupFit := g.isLt
    have laneFit := lane.isLt
    have index : flat / 768 % 8 * 768 + flat / 64 % 12 * 64 + flat % 64 =
        g.val * 768 + lane.val := by
      dsimp only [flat]
      rw [firstRow]
      omega
    change ((s.mem "candidate_vto_copy_29"
      (flat / 768 % 8 * 768 + flat / 64 % 12 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := left g lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  have rhs (lane : Fin 64) :
      (let flat := g.val % 8 * 768 + lane.val * 12 + i.2.1.val
       (s.mem "candidate_vto_copy_30" (flat % 12 * 64 + flat / 12 % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 768 + lane.val * 12 + i.2.1.val
    have laneFit := lane.isLt
    have index : flat % 12 * 64 + flat / 12 % 64 = lane.val := by
      dsimp only [flat]
      rw [firstColumn]
      omega
    change ((s.mem "candidate_vto_copy_30" (flat % 12 * 64 + flat / 12 % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := right lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  apply congrArg (Cell.mk .real)
  apply RotaryDotWords.candidate_score
  · exact lhs
  · exact rhs

private theorem score (M : Algebra Word) (s : State Word) (rows cols : Nat) (reuse : Bool) (g : Fin 8)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 12)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols reuse s g.val axes).val.mem "candidate_vbmm_3" (g.val * 144) =
      fp zero32 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have origin : address 144 g.val i = g.val * 144 := by
    simp [address, i]
  have word := score_at M s rows cols reuse g axes fit i rfl rfl left right
  exact origin ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 12 12 t
  reads : ∀ h < g, t.mem "candidate_vbmm_3" (h * 144) = fp zero32
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i

attribute [local irreducible] prepare work in
theorem execute_scored (M : Algebra Word) (reuse : Bool) (s : State Word) (left : QueryOrigin s) (right : KeyOrigin s) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 377 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_3" (g.val * 144) = fp zero32) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i) := by
  let a := prepare M 12 12 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 12 12 reuse) s a.val :=
    ⟨a.property, prepare_safe M 12 12 reuse s⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have ready : Progress s 0 a.val :=
    ⟨prepared M 12 12 reuse s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) (limits reuse) (workCode 12 12 reuse)
        (s₁.setReg "r72_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := work M 12 12 reuse s₁ g data.axes
    have ran : Trace (model M) (limits reuse) (workCode 12 12 reuse)
        (s₁.setReg "r72_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, work_safe M 12 12 reuse s₁ g data.axes
        (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
    refine ⟨t₁.val, ran, keep_axes M 12 12 reuse s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [12,12]) : h * 144 ≠ address 144 g i := by
          unfold address
          omega
        exact (frame M reuse s₁ g data.axes "candidate_vbmm_3" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : QueryOrigin s₁ := by
          intro head lane
          obtain ⟨sign, word⟩ := left head lane
          exact ⟨sign, (data.frame "candidate_vto_copy_29" _ (by decide)).trans word⟩
        have k : KeyOrigin s₁ := by
          intro lane
          obtain ⟨sign, word⟩ := right lane
          exact ⟨sign, (data.frame "candidate_vto_copy_30" _ (by decide)).trans word⟩
        exact score M s₁ 12 12 reuse ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) q k
    · intro r j outside
      exact (frame M reuse s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, ran, safe, observed⟩ := RankLoop.range_checked (model M) (limits reuse)
    "r72_group" (workCode 12 12 reuse) 8 (Progress s) advance 0 (by decide) a.val ready
  have before := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 12 reuse).symm
  exact ⟨t, pin before (exact_source reuse), fun g => observed.reads g.val g.isLt, observed.frame⟩

#axiomsClean execute_scored

end At377

namespace At391

private def port_candidate_vto_copy_31 (reuse : Bool) : RegionName := "candidate_vto_copy_31"
private def port_candidate_vto_copy_32 (reuse : Bool) : RegionName := "candidate_vto_copy_32"
private def port_candidate_vmm_3 (reuse : Bool) : RegionName := "candidate_vmm_3"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_31 := port_candidate_vto_copy_31 reuse
  let port_candidate_vto_copy_32 := port_candidate_vto_copy_32 reuse
  let port_candidate_vmm_3 := port_candidate_vmm_3 reuse
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(512))
    r75_left = tl.load($(port_candidate_vto_copy_31) + ((((((r75_row[:, None] * $(512)) + r75_lane[None, :]) / $(6144)) % $(8)) * $(6144)) + (((((r75_row[:, None] * $(512)) + r75_lane[None, :]) / $(512)) % $(12)) * $(512)) + (((r75_row[:, None] * $(512)) + r75_lane[None, :]) % $(512))), dtype=tl.float32)
    r75_right = tl.load($(port_candidate_vto_copy_32) + (((((r75_lane[:, None] * $(12)) + r75_col[None, :]) % $(12)) * $(512)) + ((((r75_lane[:, None] * $(12)) + r75_col[None, :]) / $(12)) % $(512))), dtype=tl.float32)
    r75_value = tl.dot(r75_left, r75_right)
    r75_value = r75_value.to(tl.float32)
    tl.store($(port_candidate_vmm_3) + ((r75_row[:, None] * $(12)) + r75_col[None, :]), r75_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 12 reuse).surfaceBody = slice (body reuse) 391 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r75_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r75_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 12) 
    (in0 : 49152 ≤ limits reuse (port_candidate_vto_copy_31 reuse)) (in1 : 6144 ≤ limits reuse (port_candidate_vto_copy_32 reuse)) (out : 1152 ≤ limits reuse (port_candidate_vmm_3 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 391 8) s t := by
  let p := prepare M 96 12 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 12 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 12 reuse s⟩
  have ready := prepared M 96 12 reuse s
  let t := work M 96 12 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 12 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 12 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 12 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLatentDot (queryWordAt latentWord)

def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val * 12 + i.2.1.val

private theorem injective_address (m n : Nat) (colsFit : n ≤ 12) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (reuse : Bool) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 96) (colsFit : n ≤ 12)
    (query : MemoryAs s "candidate_vto_copy_31" 49152 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_32" 6144 (fun _ => latentWord))
    (i : TileIndex [m,n]) :
    (work rest m n reuse s axes).val.mem "candidate_vmm_3" (address i) = fp scoreWord := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_3" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 512) :
      (let a := i.1.val * 512 + l.val
       (s.mem "candidate_vto_copy_31" (a/6144%8*6144+a/512%12*512+a%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue (DotWords.absorbed (decide (l.val = 0)))) := by
    let a := i.1.val * 512 + l.val
    have row := i.1.isLt
    have lane := l.isLt
    have bounded : a/6144%8*6144+a/512%12*512+a%512 < 49152 := by omega
    change (s.mem "candidate_vto_copy_31" (a/6144%8*6144+a/512%12*512+a%512)).read .real = _
    rw [query _ bounded]
    unfold queryWordAt
    rw [read_fp]
    rw [show (a/6144%8*6144+a/512%12*512+a%512)%512 = l.val by dsimp [a]; omega]
  have rhs (l : Fin 512) :
      (let a := l.val * 12 + i.2.1.val
       (s.mem "candidate_vto_copy_32" (a%12*512+a/12%512)).read .real) =
        store32 (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) := by
    let a := l.val * 12 + i.2.1.val
    have bounded : a%12*512+a/12%512 < 6144 := by omega
    change (s.mem "candidate_vto_copy_32" (a%12*512+a/12%512)).read .real = _
    rw [latent _ bounded]
    rfl
  apply congrArg (Cell.mk .real)
  apply DotWords.candidate_score rest (show 0 < 512 by decide)
  · simpa [DotWords.absorbed] using lhs (0 : Fin 512)
  · intro l
    let a := l.val * 12 + i.2.1.val
    change (s.mem "candidate_vto_copy_32" (i.2.1.val % 12 * 512 + a / 12 % 512)).read .real = _
    have column : a % 12 = i.2.1.val % 12 := by
      unfold a
      omega
    rw [← column]
    exact rhs l
  · intro l later
    have read := lhs l
    rw [decide_eq_false later] at read
    change _ = store32 (FP.cast .fp32 .ieeeValue plus16) at read
    have widens_zero : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
    let a := i.1.val * 512 + l.val
    change (s.mem "candidate_vto_copy_31"
      (a / 6144 % 8 * 6144 + a / 512 % 12 * 512 + l.val % 512)).read .real = _
    have lane : a % 512 = l.val % 512 := by
      unfold a
      omega
    rw [← lane]
    exact read.trans (congrArg store32 widens_zero)

attribute [local irreducible] prepare work in
theorem execute_scored (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (query : MemoryAs s "candidate_vto_copy_31" 49152 queryWordAt)
    (latent : MemoryAs s "candidate_vto_copy_32" 6144 (fun _ => latentWord)) :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 391 8) s t ∧
      MemoryAs t "candidate_vmm_3" 1152 (fun _ => fp scoreWord) := by
  let a := prepare rest 96 12 reuse s
  let axes := prepared rest 96 12 reuse s
  let t := work rest 96 12 reuse a.val axes
  have initial : Trace (model rest) (limits reuse) (axesCode 96 12 reuse) s a.val :=
    ⟨a.property, prepare_safe rest 96 12 reuse s⟩
  have final : Trace (model rest) (limits reuse) (workCode 96 12 reuse) a.val t.val :=
    ⟨t.property, work_safe rest 96 12 reuse a.val axes (by decide) (by decide)
      (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have q : MemoryAs a.val "candidate_vto_copy_31" 49152 queryWordAt := by
    intro i inside
    rw [same]
    exact query i inside
  have k : MemoryAs a.val "candidate_vto_copy_32" 6144 (fun _ => latentWord) := by
    intro i inside
    rw [same]
    exact latent i inside
  refine ⟨t.val, pin (pin (initial.concat final) (partition 96 12 reuse).symm) (exact_source reuse), ?_⟩
  exact flattenWords (rows := 96) "candidate_vmm_3" t.val (by decide : 0 < 12) (fun _ => fp scoreWord)
    (fun i => words rest 96 12 reuse a.val axes (by decide) (by decide) q k i)

#axiomsClean execute_scored

end At391

namespace At442

open local_mla_fa4_absorb_fwd.NormalizationWords (normalizedGamma)
open local_triton_router_cast.SourceGraph.Graph (values scalar)

private def port_candidate_vto_copy_33 (reuse : Bool) : RegionName := "candidate_vto_copy_33"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_4 (reuse : Bool) : RegionName := "candidate_vmm_4"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_33 := port_candidate_vto_copy_33 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_4 := port_candidate_vmm_4 reuse
  triton {
    r84_row = tl.arange($(rows))
    r84_col = tl.arange($(cols))
    r84_lane = tl.arange($(12))
    r84_left = tl.load($(port_candidate_vto_copy_33) + ((((((r84_row[:, None] * $(12)) + r84_lane[None, :]) / $(144)) % $(8)) * $(144)) + (((((r84_row[:, None] * $(12)) + r84_lane[None, :]) / $(12)) % $(12)) * $(12)) + (((r84_row[:, None] * $(12)) + r84_lane[None, :]) % $(12))), dtype=tl.bfloat16)
    r84_right = tl.load($(port_candidate_vindex_2) + ((((((r84_lane[:, None] * $(512)) + r84_col[None, :]) / $(512)) % $(12)) * $(576)) + (((r84_lane[:, None] * $(512)) + r84_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r84_value = tl.dot(r84_left, r84_right)
    r84_value = r84_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_4) + ((r84_row[:, None] * $(512)) + r84_col[None, :]), r84_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 512 reuse).surfaceBody = slice (body reuse) 442 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r84_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r84_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [12] "r84_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 512) 
    (in0 : 1152 ≤ limits reuse (port_candidate_vto_copy_33 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 49152 ≤ limits reuse (port_candidate_vmm_4 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 442 8) s t := by
  let p := prepare M 96 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 512 reuse s⟩
  have ready := prepared M 96 512 reuse s
  let t := work M 96 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

private def weight16 (i : Fin 12) : FP.Value .bf16 :=
  if i.val = 0 then one16 else plus16

private def FirstRow (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 12),
    s.mem "candidate_vto_copy_33" (g.val * 144 + i.val) = bf (weight16 i)

private def Latent (s : State Word) : Prop :=
  ∀ i < 73728, i % 576 < 512 → s.mem "candidate_vindex_2" i = bf ScoreWitness.keyLatent

private theorem first_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 0)) (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) =
      normalizedGamma ∧ FP.add .ieeeValue zero32 normalizedGamma = normalizedGamma ∧
      FP.add .ieeeValue normalizedGamma zero32 = normalizedGamma ∧
      FP.cast .bf16 .ieeeValue normalizedGamma = ScoreWitness.keyLatent := by
  decide +kernel

private theorem tail_product (j : Fin 12) (off : j.val ≠ 0) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 j))
      (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) = zero32 := by
  unfold weight16
  rw [if_neg off]
  decide +kernel

/-- The first query has one unit probability and 11 positive zero probabilities. -/
theorem first_value {m n : Nat} (rest : Algebra Word)
    (probability : Values Word .bf16 [m,12]) (latent : Values Word .bf16 [12,n])
    (i : TileIndex [m,n])
    (readsProb : ∀ j : Fin 12, probability (i.1,j,PUnit.unit) = store16 (weight16 j))
    (readsLatent : ∀ j : Fin 12, latent (j,i.2.1,PUnit.unit) = store16 ScoreWitness.keyLatent) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i)) = bf ScoreWitness.keyLatent := by
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i = store32 normalizedGamma := by
    apply sparse_dot_bf16 rest (by decide : 0 < 12) probability latent i normalizedGamma _ _
      first_product.2.1 first_product.2.2.1
    · rw [readsProb, readsLatent]
      exact first_product.1
    · intro j hj
      rw [readsProb j, readsLatent j]
      exact tail_product j hj
  rw [value]
  exact congrArg bf first_product.2.2.2

def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val*512+i.2.1.val

def FirstValueRows (s : State Word) : Prop :=
  ∀ (group : Fin 8) (col : Fin 512),
    s.mem "candidate_vmm_4" (group.val * 6144 + col.val) = bf ScoreWitness.keyLatent

private theorem injective_address (m n : Nat) (colsFit : n ≤ 512) :
    Function.Injective (@address m n) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem words (rest : Algebra Word) (m n : Nat) (reuse : Bool) (s : State Word) (axes : Axes m n s)
    (rowsFit : m ≤ 96) (colsFit : n ≤ 512)
    (weights : FirstRow s)
    (latent : Latent s)
    (group : Fin 8) (i : TileIndex [m,n]) (first : i.1.val = group.val * 12) :
    (work rest m n reuse s axes).val.mem "candidate_vmm_4" (address i) = bf ScoreWitness.keyLatent := by
  simp only [work]
  erw [State.scatter_readback "candidate_vmm_4" address _ _ i (injective_address m n colsFit)]
  try dsimp only
  have lhs (l : Fin 12) :
      (let a := i.1.val * 12 + l.val
       (s.mem "candidate_vto_copy_33" (a/144%8*144+a/12%12*12+l.val%12)).read .bf16) =
        store16 (weight16 l) := by
    let a := i.1.val * 12 + l.val
    have hgroup := group.isLt
    have hl := l.isLt
    change (s.mem "candidate_vto_copy_33" (a/144%8*144+a/12%12*12+l.val%12)).read .bf16 = _
    have off : a/144%8*144+a/12%12*12+l.val%12 = group.val * 144 + l.val := by
      dsimp only [a]
      rw [first]
      omega
    rw [off,weights group l,read_bf]
  have rhs (l : Fin 12) :
      (let a := l.val * 512 + i.2.1.val
       (s.mem "candidate_vindex_2" (a/512%12*576+i.2.1.val%512)).read .bf16) = store16 ScoreWitness.keyLatent := by
    let a := l.val * 512 + i.2.1.val
    change (s.mem "candidate_vindex_2" (a/512%12*576+i.2.1.val%512)).read .bf16 = _
    rw [latent _ (by omega) (by omega),read_bf]
  apply first_value rest
  · exact lhs
  · exact rhs

attribute [local irreducible] prepare work in
theorem execute_weighted (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (probability : FirstRow s) (latent : Latent s) :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 442 8) s t ∧ FirstValueRows t := by
  let a := prepare rest 96 512 reuse s
  let axes := prepared rest 96 512 reuse s
  let t := work rest 96 512 reuse a.val axes
  have setup : Trace (model rest) (limits reuse) (axesCode 96 512 reuse) s a.val :=
    ⟨a.property, prepare_safe rest 96 512 reuse s⟩
  have done : Trace (model rest) (limits reuse) (workCode 96 512 reuse) a.val t.val :=
    ⟨t.property, work_safe rest 96 512 reuse a.val axes (by decide) (by decide)
      (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have q : FirstRow a.val := by
    intro g i
    rw [same]
    exact probability g i
  have k : Latent a.val := by
    intro i hi valid
    rw [same]
    exact latent i hi valid
  refine ⟨t.val, pin (pin (setup.concat done) (partition 96 512 reuse).symm) (exact_source reuse), ?_⟩
  intro g c
  have gh := g.isLt
  let row : Fin 96 := ⟨g.val * 12, by omega⟩
  have read := words rest 96 512 reuse a.val axes (by decide) (by decide) q k g (row,c,PUnit.unit) rfl
  change t.val.mem "candidate_vmm_4" (g.val * 6144 + c.val) = _
  simpa [address, row, Nat.mul_assoc] using read

#axiomsClean execute_weighted

end At442

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.FirstPanel
