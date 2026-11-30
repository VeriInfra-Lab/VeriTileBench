import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateRotaryPack (QueryOrigin KeyOrigin)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (n0 : Nat) (n1 : Nat) (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(64))
    for r63_group in range($(8)) {
      r63_left = tl.load($(candidate_vto_copy_20_ptr) + (((((((r63_group % $(8)) * $(n0)) + (r63_row[:, None] * $(64)) + r63_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r63_group % $(8)) * $(n0)) + (r63_row[:, None] * $(64)) + r63_lane[None, :]) / $(64)) % $(48)) * $(64)) + ((((r63_group % $(8)) * $(n0)) + (r63_row[:, None] * $(64)) + r63_lane[None, :]) % $(64))), dtype=tl.float32)
      r63_right = tl.load($(candidate_vto_copy_21_ptr) + ((((((r63_group % $(8)) * $(n0)) + (r63_lane[:, None] * $(48)) + r63_col[None, :]) % $(48)) * $(64)) + (((((r63_group % $(8)) * $(n0)) + (r63_lane[:, None] * $(48)) + r63_col[None, :]) / $(48)) % $(64))), dtype=tl.float32)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.float32)
      tl.store($(candidate_vbmm_1_ptr) + ((r63_group * $(n1)) + (r63_row[:, None] * $(48)) + r63_col[None, :]), r63_value)
    }
  }

theorem source (shifted : Bool) :
    (code 3072 2304 48 48).surfaceBody = ((SourceLayout.candidateBody shifted).drop 325).take 4 := by
  cases shifted <;> rfl

def axesCode (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (code n0 n1 rows cols).surfaceBody.take 3

def groupCode (n0 : Nat) (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n0 n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n0 : Nat) (n1 : Nat) (rows cols : Nat) :
    (code n0 n1 rows cols).surfaceBody = axesCode n0 n1 rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n0 n1 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r63_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode n0 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest n0 n1 rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode n0 n1 rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode n0 n1 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤48) (colsFit : cols≤48) (groupFit : group<8)
    (source0 : 24576≤b "candidate_vto_copy_28") (source1 : 3072≤b "candidate_vto_copy_29") (out : 18432≤b "candidate_vbmm_3") (fixed_n0 : n0=3072) (fixed_n1 : n1=2304) :
    Safety.traceSafeList (model rest) b (groupCode n0 n1 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n1]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem keep_axes (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest n0 n1 rows cols s group axes).val := by
  constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def address {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*48+i.2.1.val

theorem address_injective (rows cols stride group : Nat) (fit : cols≤48) :
    Function.Injective (@address rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (n0 n1 : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_3" ∨ ∀ i : TileIndex [rows,cols], off≠address n1 g i) :
    (group_run rest n0 n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_3" (address n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private abbrev limits := BufferBounds.bounds

private theorem score_at (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (fit : cols ≤ 48) (fixed_n0 : n0 = 3072)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (group_run M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_3"
      (address n1 g.val i) = fp zero32 := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_3" (address n1 g.val) _ _ i
    (address_injective rows cols n1 g.val fit)]
  try dsimp only
  simp only [fixed_n0, canonical_fp32_load]
  have lhs (lane : Fin 64) :
      (let flat := g.val % 8 * 3072 + i.1.val * 64 + lane.val
       (s.mem "candidate_vto_copy_28"
        (flat / 3072 % 8 * 3072 + flat / 64 % 48 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 3072 + i.1.val * 64 + lane.val
    have groupFit := g.isLt
    have laneFit := lane.isLt
    have index : flat / 3072 % 8 * 3072 + flat / 64 % 48 * 64 + flat % 64 =
        g.val * 3072 + lane.val := by
      dsimp only [flat]
      rw [firstRow]
      omega
    change ((s.mem "candidate_vto_copy_28"
      (flat / 3072 % 8 * 3072 + flat / 64 % 48 * 64 + flat % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := left g lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  have rhs (lane : Fin 64) :
      (let flat := g.val % 8 * 3072 + lane.val * 48 + i.2.1.val
       (s.mem "candidate_vto_copy_29" (flat % 48 * 64 + flat / 48 % 64)).read .real).f32 |> ZeroWords.IsZero := by
    let flat := g.val % 8 * 3072 + lane.val * 48 + i.2.1.val
    have laneFit := lane.isLt
    have index : flat % 48 * 64 + flat / 48 % 64 = lane.val := by
      dsimp only [flat]
      rw [firstColumn]
      omega
    change ((s.mem "candidate_vto_copy_29" (flat % 48 * 64 + flat / 48 % 64)).read .real).f32 |> ZeroWords.IsZero
    obtain ⟨sign, word⟩ := right lane
    rw [index, word, read_fp]
    exact ⟨sign, rfl⟩
  apply congrArg (Cell.mk .real)
  apply RotaryDotWords.candidate_score
  · exact lhs
  · exact rhs

private theorem score (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 48)
    (fixed_n0 : n0 = 3072) (left : QueryOrigin s) (right : KeyOrigin s) :
    (group_run M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_3" (g.val * n1) =
      fp zero32 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have origin : address n1 g.val i = g.val * n1 := by
    simp [address, i]
  have word := score_at M s n0 n1 rows cols g axes fit fixed_n0 i rfl rfl left right
  exact origin ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 48 48 t
  reads : ∀ h < g, t.mem "candidate_vbmm_3" (h * 2304) = fp zero32
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) (left : QueryOrigin s) (right : KeyOrigin s) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 325 |>.take 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_3" (g.val * 2304) = fp zero32) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i) := by
  let a := prepare M 3072 2304 48 48 s
  have initial : Trace (model M) limits (axesCode 3072 2304 48 48) s a.val :=
    ⟨a.property, prepare_safe M 3072 2304 48 48 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have ready : Progress s 0 a.val :=
    ⟨axes_ready M 3072 2304 48 48 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) limits (groupCode 3072 2304 48 48)
        (s₁.setReg "r63_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := group_run M 3072 2304 48 48 s₁ g data.axes
    have ran : Trace (model M) limits (groupCode 3072 2304 48 48)
        (s₁.setReg "r63_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, group_safe M 3072 2304 48 48 s₁ g data.axes limits
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rfl rfl⟩
    refine ⟨t₁.val, ran, keep_axes M 3072 2304 48 48 s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [48,48]) : h * 2304 ≠ address 2304 g i := by
          unfold address
          omega
        exact (frame M 3072 2304 s₁ g data.axes "candidate_vbmm_3" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : QueryOrigin s₁ := by
          intro head lane
          obtain ⟨sign, word⟩ := left head lane
          exact ⟨sign, (data.frame "candidate_vto_copy_28" _ (by decide)).trans word⟩
        have k : KeyOrigin s₁ := by
          intro lane
          obtain ⟨sign, word⟩ := right lane
          exact ⟨sign, (data.frame "candidate_vto_copy_29" _ (by decide)).trans word⟩
        exact score M s₁ 3072 2304 48 48 ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) rfl q k
    · intro r j outside
      exact (frame M 3072 2304 s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) limits
    "r63_group" 8 (groupCode 3072 2304 48 48) (Progress s) a.val ready advance
  have ran : Trace (model M) limits (code 3072 2304 48 48).surfaceBody s t := by
    rw [partition]
    exact initial.concat loop
  rw [source shifted] at ran
  exact ⟨t, ran, fun g => observed.reads g.val g.isLt, observed.frame⟩


#axiomsClean source
#axiomsClean score_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryScore
