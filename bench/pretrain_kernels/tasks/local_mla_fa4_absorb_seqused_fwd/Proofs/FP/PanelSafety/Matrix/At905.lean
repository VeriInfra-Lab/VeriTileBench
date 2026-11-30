import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At905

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


namespace At905

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_18  : RegionName := "candidate_vbmm_18"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_18 := port_candidate_vbmm_18
  triton {
    r172_row = tl.arange($(rows))
    r172_col = tl.arange($(cols))
    r172_lane = tl.arange($(128))
    for r172_group in range($(8)) {
      r172_left = tl.load($(port_candidate_vmm_1) + (((((((r172_group % $(8)) * $(4096)) + (r172_row[:, None] * $(128)) + r172_lane[None, :]) / $(128)) % $(32)) * $(1536)) + ((((((r172_group % $(8)) * $(4096)) + (r172_row[:, None] * $(128)) + r172_lane[None, :]) / $(4096)) % $(8)) * $(192)) + ((((r172_group % $(8)) * $(4096)) + (r172_row[:, None] * $(128)) + r172_lane[None, :]) % $(128)) + $(294912)), dtype=tl.bfloat16)
      r172_right = tl.load($(port_candidate_vto_copy_5) + (((((((r172_group % $(8)) * $(65536)) + (r172_lane[:, None] * $(512)) + r172_col[None, :]) / $(65536)) % $(8)) * $(131072)) + ((((((r172_group % $(8)) * $(65536)) + (r172_lane[:, None] * $(512)) + r172_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r172_group % $(8)) * $(65536)) + (r172_lane[:, None] * $(512)) + r172_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r172_value = tl.dot(r172_left, r172_right)
      r172_value = r172_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_18) + ((r172_group * $(16384)) + (r172_row[:, None] * $(512)) + r172_col[None, :]), r172_value)
    }
  }

private theorem exact_source  : (code 32 512).surfaceBody = slice body 905 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r172_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r172_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [128] "r172_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r172_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r172_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512) (groupFits : group < 8)
    (in0 : 442368 ≤ limits (port_candidate_vmm_1)) (in1 : 1048576 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_18)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat)  (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 905 4) s t := by
  let p := prepare M 32 512 s
  have initial : Trace (model M) limits (axesCode 32 512) s p.val :=
    ⟨p.property, prepare_safe M 32 512 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 512 u) :
      ∃ t, Trace (model M) limits (workCode 32 512) (seed g u) t ∧ Axes 32 512 t := by
    let t := work M 32 512 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 512 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 32 512 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r172_group"
    (workCode 32 512) 8 (fun _ u => Axes 32 512 u) advance 0 (by decide) p.val
    (prepared M 32 512 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 512).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_cp_absorb_fwd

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

theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512)
    (groupFit : group < 8)
    (inputs : MemoryAs s "candidate_vmm_1" 442368
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows,cols]) :
    (work rest rows cols s group axes).val.mem "candidate_vbmm_18"
        (group * 16384 + i.1.val * 512 + i.2.1.val) =
      bf (DotWords.absorbed (decide (i.2.1.val = 0))) := by
  simp only [work]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm_18"
    (fun j => group * 16384 + j.1.val * 512 + j.2.1.val) _ _ i (address_injective rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have hr : r < 32 := i.1.isLt.trans_le rowsFit
  have hc : c < 512 := i.2.1.isLt.trans_le colsFit
  have lhs (lane : Fin 128) :
      (let l := lane.val
       let a := group % 8 * 4096 + r * 128 + l
       (s.mem "candidate_vmm_1" (a / 128 % 32 * 1536 + a / 4096 % 8 * 192 + a % 128 + 294912)).read .bf16) =
        store16 (headLane Bool.true (decide (lane.val = 0))) := by
    dsimp only
    rw [query_address group r lane.val groupFit hr lane.isLt]
    rw [inputs _ (by omega), read_bf]
    rw [show (r * 1536 + group * 192 + lane.val + 294912) % 192 = lane.val by omega]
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
    (group : Nat) (axes : Axes 32 512 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_18" ∨ ∀ i : TileIndex [32,512], off ≠ writeAddress group i) :
    (work rest 32 512 s group axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_18" (writeAddress group) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def outputWord (off : Nat) : Cell Word := bf (DotWords.absorbed (decide (off % 512 = 0)))

private structure Progress (s : State Word) (group : Nat) (a : State Word) : Prop where
  axes : Axes 32 512 a
  data : MemoryAs a "candidate_vbmm_18" (group * 16384) outputWord
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_18" ∨ 131072 ≤ off → a.mem r off = s.mem r off

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

attribute [local irreducible] prepare work in
theorem execute_formed (rest : Algebra Word) (s : State Word)
    (queries : MemoryAs s "candidate_vmm_1" 442368
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    :
    ∃ t, Trace (model rest) limits (slice body 905 4) s t ∧
      MemoryAs t "candidate_vbmm_18" 131072 outputWord ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_18" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 32 512 s
  have first : Trace (model rest) limits (axesCode 32 512) s a.val :=
    ⟨a.property, prepare_safe rest 32 512 s⟩
  have same : a.val.mem = s.mem := prepare_memory rest 32 512 s
  have start : Progress s 0 a.val :=
    ⟨prepared rest 32 512 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (valid : Progress s g p) :
      ∃ t, Trace (model rest) limits (workCode 32 512)
        (p.setReg "r172_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := work rest 32 512 p g valid.axes
    have step : Trace (model rest) limits (workCode 32 512)
        (p.setReg "r172_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, work_safe rest 32 512 p g valid.axes
        (Nat.le_refl _) (Nat.le_refl _) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    have left := memory_preserve valid.frame (by decide : ("candidate_vmm_1" : RegionName) ≠ "candidate_vbmm_18") queries
    have right := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_18") weights
    refine ⟨t.val,step,keep_axes rest 32 512 p g valid.axes,?_,?_⟩
    · intro off inside
      by_cases previous : off < g * 16384
      · have away (i : TileIndex [32,512]) : off ≠ writeAddress g i := by
          unfold writeAddress
          omega
        exact (frame rest p g valid.axes "candidate_vbmm_18" off (Or.inr away)).trans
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
        exact word_at rest 32 512 p g valid.axes (Nat.le_refl _) (Nat.le_refl _) live left right i
    · intro r off outside
      have away : r ≠ "candidate_vbmm_18" ∨ ∀ i : TileIndex [32,512], off ≠ writeAddress g i := by
        refine outside.imp_right (fun far i => ?_)
        have row := i.1.isLt
        have col := i.2.1.isLt
        unfold writeAddress
        omega
      exact (frame rest p g valid.axes r off away).trans (valid.frame r off outside)
  obtain ⟨t, ran, safe, finished⟩ := RankLoop.range_checked (model rest) limits
    "r172_group" (workCode 32 512) 8 (Progress s) advance 0 (by decide) a.val start
  have combined := pin (first.concat (Trace.rangeStmt ran safe)) (partition 32 512).symm
  exact ⟨t, pin combined (exact_source), finished.data, finished.frame⟩

#axiomsClean word_at
#axiomsClean execute_formed

end At905

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At905
