import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateHeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.WideDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateWideScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open CandidateHeadPack (Packed)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev QueryOrigin (s : State Word) := Packed s "candidate_vto_copy_22" Bool.true
private abbrev KeyOrigin (s : State Word) := Packed s "candidate_vto_copy_23" Bool.false

def code (n0 n1 rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r68_row = tl.arange($(rows))
    r68_col = tl.arange($(cols))
    r68_lane = tl.arange($(256))
    for r68_group in range($(8)) {
      r68_left = tl.load($(candidate_vto_copy_22_ptr) + (((((((r68_group % $(8)) * $(n0)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r68_group % $(8)) * $(n0)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) / $(256)) % $(48)) * $(256)) + ((((r68_group % $(8)) * $(n0)) + (r68_row[:, None] * $(256)) + r68_lane[None, :]) % $(256))), dtype=tl.float32)
      r68_right = tl.load($(candidate_vto_copy_23_ptr) + (((((((r68_group % $(8)) * $(n0)) + (r68_lane[:, None] * $(48)) + r68_col[None, :]) / $(n0)) % $(8)) * $(n0)) + (((((r68_group % $(8)) * $(n0)) + (r68_lane[:, None] * $(48)) + r68_col[None, :]) % $(48)) * $(256)) + (((((r68_group % $(8)) * $(n0)) + (r68_lane[:, None] * $(48)) + r68_col[None, :]) / $(48)) % $(256))), dtype=tl.float32)
      r68_value = tl.dot(r68_left, r68_right)
      r68_value = r68_value.to(tl.float32)
      tl.store($(candidate_vbmm_2_ptr) + ((r68_group * $(n1)) + (r68_row[:, None] * $(48)) + r68_col[None, :]), r68_value)
    }
  }

theorem source :
    (code 12288 2304 48 48).surfaceBody = ((Kernels.candidate.surfaceBody).drop 348).take 4 := by
  rfl

def axesCode (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (code n0 n1 rows cols).surfaceBody.take 3

def groupCode (n0 : Nat) (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n0 n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n0 : Nat) (n1 : Nat) (rows cols : Nat) :
    (code n0 n1 rows cols).surfaceBody = axesCode n0 n1 rows cols ++
      [.forRangeDyn "r68_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n0 n1 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r68_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r68_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r68_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode n0 n1 rows cols) (s.setReg "r68_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤48) (colsFit : cols≤48) (groupFit : group<8)
    (source0 : 98304≤b "candidate_vto_copy_22") (source1 : 98304≤b "candidate_vto_copy_23") (out : 18432≤b "candidate_vbmm_2") (fixed_n0 : n0=12288) (fixed_n1 : n1=2304) :
    Safety.traceSafeList (model rest) b (groupCode n0 n1 rows cols) (s.setReg "r68_group" .nat [] (fun _=>group)) := by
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
    (outside : r≠"candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address n1 g i) :
    (group_run rest n0 n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_2" (address n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private abbrev limits := ProjectionPrefix.bounds


private theorem score_at (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (fit : cols ≤ 48) (fixed_n0 : n0 = 12288)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (group_run M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_2"
      (address n1 g.val i) = fp scoreWord := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_2" (address n1 g.val) _ _ i
    (address_injective rows cols n1 g.val fit)]
  try dsimp only
  simp only [fixed_n0, canonical_fp32_load]
  have gFit := g.isLt
  let q (j : Fin 256) := g.val % 8 * 12288 + i.1.val * 256 + j.val
  let k (j : Fin 256) := g.val % 8 * 12288 + j.val * 48 + i.2.1.val
  have leftIndex (j : Fin 256) :
      q j / 12288 % 8 * 12288 + q j / 256 % 48 * 256 + q j % 256 = g.val * 12288 + j.val := by
    have lane := j.isLt
    dsimp only [q]
    rw [firstRow]
    omega
  have rightIndex (j : Fin 256) :
      k j / 12288 % 8 * 12288 + k j % 48 * 256 + k j / 48 % 256 = g.val * 12288 + j.val := by
    have lane := j.isLt
    dsimp only [k]
    rw [firstColumn]
    omega
  apply congrArg (Cell.mk .real)
  apply local_mla_fa4_te_rope_thd_nonabsorb_fwd.WideDotWords.observed M (by decide : 0 < 256)
  · change (s.mem "candidate_vto_copy_22" (q 0 / 12288 % 8 * 12288 +
      q 0 / 256 % 48 * 256 + q 0 % 256)).read .real = _
    rw [leftIndex, Fin.val_zero, Nat.add_zero, left.first g, read_fp]
  · change (s.mem "candidate_vto_copy_23" (k 0 / 12288 % 8 * 12288 +
      k 0 % 48 * 256 + k 0 / 48 % 256)).read .real = _
    rw [rightIndex, Fin.val_zero, Nat.add_zero, right.first g, read_fp]
  · intro j off
    change IsZero ((s.mem "candidate_vto_copy_22" (q j / 12288 % 8 * 12288 +
      q j / 256 % 48 * 256 + q j % 256)).read .real).f32
    obtain ⟨sign, word⟩ := left.later g j off
    rw [leftIndex, word, read_fp]
    exact ⟨sign, rfl⟩
  · intro j off
    change IsZero ((s.mem "candidate_vto_copy_23" (k j / 12288 % 8 * 12288 +
      k j % 48 * 256 + k j / 48 % 256)).read .real).f32
    obtain ⟨sign, word⟩ := right.later g j off
    rw [rightIndex, word, read_fp]
    exact ⟨sign, rfl⟩

private theorem keep_packed {s t : State Word} {r : RegionName} {side : Bool}
    (frame : ∀ (port : RegionName) (i : Nat), port ≠ "candidate_vbmm_2" → t.mem port i = s.mem port i)
    (outside : r ≠ "candidate_vbmm_2") (source : Packed s r side) :
    Packed t r side where
  first g := (frame r (g.val * 12288) outside).trans (source.first g)
  later g j off := by
    obtain ⟨sign, witness⟩ := source.later g j off
    exact ⟨sign, (frame r (g.val * 12288 + j.val) outside).trans witness⟩

private theorem score (M : Algebra Word) (s : State Word) (n0 n1 rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 48)
    (fixed_n0 : n0 = 12288) (left : QueryOrigin s) (right : KeyOrigin s) :
    (group_run M n0 n1 rows cols s g.val axes).val.mem "candidate_vbmm_2" (g.val * n1) =
      fp scoreWord := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have origin : address n1 g.val i = g.val * n1 := by
    simp [address, i]
  have word := score_at M s n0 n1 rows cols g axes fit fixed_n0 i rfl rfl left right
  exact origin ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 48 48 t
  reads : ∀ h < g, t.mem "candidate_vbmm_2" (h * 2304) = fp scoreWord
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_2" → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (s : State Word) (left : QueryOrigin s) (right : KeyOrigin s) :
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody).drop 348 |>.take 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_2" (g.val * 2304) = fp scoreWord) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_2" → t.mem r i = s.mem r i) := by
  let a := prepare M 12288 2304 48 48 s
  have initial : Trace (model M) limits (axesCode 12288 2304 48 48) s a.val :=
    ⟨a.property, prepare_safe M 12288 2304 48 48 s limits⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have ready : Progress s 0 a.val :=
    ⟨axes_ready M 12288 2304 48 48 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) limits (groupCode 12288 2304 48 48)
        (s₁.setReg "r68_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := group_run M 12288 2304 48 48 s₁ g data.axes
    have ran : Trace (model M) limits (groupCode 12288 2304 48 48)
        (s₁.setReg "r68_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, group_safe M 12288 2304 48 48 s₁ g data.axes limits
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rfl rfl⟩
    refine ⟨t₁.val, ran, keep_axes M 12288 2304 48 48 s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [48,48]) : h * 2304 ≠ address 2304 g i := by
          unfold address
          omega
        exact (frame M 12288 2304 s₁ g data.axes "candidate_vbmm_2" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : QueryOrigin s₁ :=
          keep_packed data.frame (by decide : ("candidate_vto_copy_22" : RegionName) ≠ "candidate_vbmm_2") left
        have k : KeyOrigin s₁ :=
          keep_packed data.frame (by decide : ("candidate_vto_copy_23" : RegionName) ≠ "candidate_vbmm_2") right
        exact score M s₁ 12288 2304 48 48 ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) rfl q k
    · intro r j outside
      exact (frame M 12288 2304 s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) limits
    "r68_group" 8 (groupCode 12288 2304 48 48) (Progress s) a.val ready advance
  have ran : Trace (model M) limits (code 12288 2304 48 48).surfaceBody s t := by
    rw [partition]
    exact initial.concat loop
  rw [source] at ran
  exact ⟨t, ran, fun g => observed.reads g.val g.isLt, observed.frame⟩


#axiomsClean source
#axiomsClean score_at
#axiomsClean keep_packed
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateWideScore
