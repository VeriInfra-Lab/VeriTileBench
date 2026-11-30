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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At919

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


namespace At919

private def port_candidate_vto_copy_52  : RegionName := "candidate_vto_copy_52"
private def port_candidate_vto_copy_53  : RegionName := "candidate_vto_copy_53"
private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_52 := port_candidate_vto_copy_52
  let port_candidate_vto_copy_53 := port_candidate_vto_copy_53
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  triton {
    r175_row = tl.arange($(rows))
    r175_col = tl.arange($(cols))
    r175_lane = tl.arange($(64))
    for r175_group in range($(8)) {
      r175_left = tl.load($(port_candidate_vto_copy_52) + (((((((r175_group % $(8)) * $(2048)) + (r175_row[:, None] * $(64)) + r175_lane[None, :]) / $(2048)) % $(8)) * $(2048)) + ((((((r175_group % $(8)) * $(2048)) + (r175_row[:, None] * $(64)) + r175_lane[None, :]) / $(64)) % $(32)) * $(64)) + ((((r175_group % $(8)) * $(2048)) + (r175_row[:, None] * $(64)) + r175_lane[None, :]) % $(64))), dtype=tl.float32)
      r175_right = tl.load($(port_candidate_vto_copy_53) + ((((((r175_group % $(8)) * $(2048)) + (r175_lane[:, None] * $(32)) + r175_col[None, :]) % $(32)) * $(64)) + (((((r175_group % $(8)) * $(2048)) + (r175_lane[:, None] * $(32)) + r175_col[None, :]) / $(32)) % $(64))), dtype=tl.float32)
      r175_value = tl.dot(r175_left, r175_right)
      r175_value = r175_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_19) + ((r175_group * $(1024)) + (r175_row[:, None] * $(32)) + r175_col[None, :]), r175_value)
    }
  }

private theorem exact_source  : (code 32 32).surfaceBody = slice body 919 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r175_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r175_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r175_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r175_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r175_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 32) (groupFits : group < 8)
    (in0 : 16384 ≤ limits (port_candidate_vto_copy_52)) (in1 : 2048 ≤ limits (port_candidate_vto_copy_53)) (out : 8192 ≤ limits (port_candidate_vbmm_19)) :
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
    ∃ t, Trace (model M) limits (slice body 919 4) s t := by
  let p := prepare M 32 32 s
  have initial : Trace (model M) limits (axesCode 32 32) s p.val :=
    ⟨p.property, prepare_safe M 32 32 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 32 u) :
      ∃ t, Trace (model M) limits (workCode 32 32) (seed g u) t ∧ Axes 32 32 t := by
    let t := work M 32 32 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 32 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 32 32 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r175_group"
    (workCode 32 32) 8 (fun _ u => Axes 32 32 u) advance 0 (by decide) p.val
    (prepared M 32 32 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 32).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_cp_absorb_fwd

open local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

def QueryOrigin (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 64), ∃ sign,
    s.mem "candidate_vto_copy_52" (g.val * 2048 + i.val) = fp (FP.round .fp32 .ieeeValue 0 sign)

def KeyOrigin (s : State Word) : Prop :=
  ∀ i : Fin 64, ∃ sign,
    s.mem "candidate_vto_copy_53" i.val = fp (FP.round .fp32 .ieeeValue 0 sign)

def address {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*32+i.2.1.val

theorem address_injective (rows cols stride group : Nat) (fit : cols≤32) :
    Function.Injective (@address rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_19" ∨ ∀ i : TileIndex [rows,cols], off≠address 1024 g i) :
    (work rest rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_19" (address 1024 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private theorem score_at (M : Algebra Word) (s : State Word) (rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (fit : cols ≤ 32)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols s g.val axes).val.mem "candidate_vbmm_19"
      (address 1024 g.val i) = fp zero32 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_19" (address 1024 g.val) _ _ i
    (address_injective rows cols 1024 g.val fit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  have lhs (lane : Fin 64) :
      (let flat := g.val % 8 * 2048 + i.1.val * 64 + lane.val
       (s.mem "candidate_vto_copy_52"
        (flat / 2048 % 8 * 2048 + flat / 64 % 32 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 2048 + i.1.val * 64 + lane.val
    have groupFit := g.isLt
    have laneFit := lane.isLt
    have index : flat / 2048 % 8 * 2048 + flat / 64 % 32 * 64 + flat % 64 =
        g.val * 2048 + lane.val := by
      dsimp only [flat]
      rw [firstRow]
      omega
    change ((s.mem "candidate_vto_copy_52"
      (flat / 2048 % 8 * 2048 + flat / 64 % 32 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := left g lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  have rhs (lane : Fin 64) :
      (let flat := g.val % 8 * 2048 + lane.val * 32 + i.2.1.val
       (s.mem "candidate_vto_copy_53" (flat % 32 * 64 + flat / 32 % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 2048 + lane.val * 32 + i.2.1.val
    have laneFit := lane.isLt
    have index : flat % 32 * 64 + flat / 32 % 64 = lane.val := by
      dsimp only [flat]
      rw [firstColumn]
      omega
    change ((s.mem "candidate_vto_copy_53" (flat % 32 * 64 + flat / 32 % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := right lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  apply congrArg (Cell.mk .real)
  apply RotaryDotWords.candidate_score
  · exact lhs
  · exact rhs

private theorem score (M : Algebra Word) (s : State Word) (rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 32)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols s g.val axes).val.mem "candidate_vbmm_19" (g.val * 1024) =
      fp zero32 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have origin : address 1024 g.val i = g.val * 1024 := by
    simp [address, i]
  have word := score_at M s rows cols g axes fit i rfl rfl left right
  exact origin ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 32 32 t
  reads : ∀ h < g, t.mem "candidate_vbmm_19" (h * 1024) = fp zero32
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_19" → t.mem r i = s.mem r i

attribute [local irreducible] prepare work in
theorem execute_scored (M : Algebra Word) (s : State Word) (left : QueryOrigin s) (right : KeyOrigin s) :
    ∃ t, Trace (model M) limits (slice body 919 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_19" (g.val * 1024) = fp zero32) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_19" → t.mem r i = s.mem r i) := by
  let a := prepare M 32 32 s
  have initial : Trace (model M) limits (axesCode 32 32) s a.val :=
    ⟨a.property, prepare_safe M 32 32 s⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have ready : Progress s 0 a.val :=
    ⟨prepared M 32 32 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) limits (workCode 32 32)
        (s₁.setReg "r175_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := work M 32 32 s₁ g data.axes
    have ran : Trace (model M) limits (workCode 32 32)
        (s₁.setReg "r175_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, work_safe M 32 32 s₁ g data.axes
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    refine ⟨t₁.val, ran, keep_axes M 32 32 s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [32,32]) : h * 1024 ≠ address 1024 g i := by
          unfold address
          omega
        exact (frame M s₁ g data.axes "candidate_vbmm_19" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : QueryOrigin s₁ := by
          intro head lane
          obtain ⟨sign, word⟩ := left head lane
          exact ⟨sign, (data.frame "candidate_vto_copy_52" _ (by decide)).trans word⟩
        have k : KeyOrigin s₁ := by
          intro lane
          obtain ⟨sign, word⟩ := right lane
          exact ⟨sign, (data.frame "candidate_vto_copy_53" _ (by decide)).trans word⟩
        exact score M s₁ 32 32 ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) q k
    · intro r j outside
      exact (frame M s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, ran, safe, observed⟩ := RankLoop.range_checked (model M) limits
    "r175_group" (workCode 32 32) 8 (Progress s) advance 0 (by decide) a.val ready
  have before := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 32).symm
  exact ⟨t, pin before (exact_source), fun g => observed.reads g.val g.isLt, observed.frame⟩

#axiomsClean execute_scored

end At919

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At919
