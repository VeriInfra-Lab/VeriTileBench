import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceHeadDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_triton_router_cast.SourceGraph.Graph (values)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := WitnessInput.bounds

def code (rows cols : Nat) : ComputeKernel :=
  let vbmm_4 : RegionName := "vbmm_4"
  let vcat_6 : RegionName := "vcat_6"
  let vmul_22 : RegionName := "vmul_22"
  triton {
    r87_row = tl.arange($(rows))
    r87_col = tl.arange($(cols))
    r87_lane = tl.arange($(128))
    for r87_group in range($(8)) {
      r87_left = tl.load($(vcat_6) + (((((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) / $(32768)) % $(8)) * $(32768)) + ((((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) / $(256)) % $(128)) * $(256)) + ((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) % $(256))), dtype=tl.bfloat16)
      r87_right = tl.load($(vmul_22) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r87_value = tl.dot(r87_left, r87_right)
      r87_value = r87_value.to(tl.bfloat16)
      tl.store($(vbmm_4) + ((r87_group * $(32768)) + (r87_row[:, None] * $(128)) + r87_col[None, :]), r87_value)
    }
  }

theorem source :
    (code 256 128).surfaceBody = ((Kernels.original.surfaceBody).drop 452).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r87_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r87_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r87_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r87_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r87_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "vcat_6") (source1 : 131072≤b "vmul_22") (out : 262144≤b "vbmm_4") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r87_group" .nat [] (fun _=>group)) := by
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

theorem keep_axes (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest rows cols s group axes).val := by
  constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]



private abbrev nan := bf (FP.Value.qNaN .bf16)
private def address {m n : Nat} (g : Nat) (i : TileIndex [m, n]) :=
  g * 32768 + i.1.val * 128 + i.2.1.val

private theorem address_injective (m n g : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem first_word (M : Algebra Word) (m n : Nat) (s : State Word)
    (axes : Axes m n s) (row : 0 < m) (col : 0 < n) (colsFit : n ≤ 128)
    (known : s.mem "vmul_22" 0 = nan) :
    (group_run M m n s 0 axes).val.mem "vbmm_4" 0 = nan := by
  let i : TileIndex [m, n] := (⟨0, row⟩, ⟨0, col⟩, PUnit.unit)
  change (group_run M m n s 0 axes).val.mem "vbmm_4" (address 0 i) = nan
  simp only [group_run]
  erw [State.scatter_readback "vbmm_4" (address 0) _ _ i (address_injective m n 0 colsFit)]
  try dsimp only
  apply local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot.from_right M _ _ i ⟨0, by decide⟩
  dsimp only [i]
  change (s.mem "vmul_22" 0).read .bf16 = _
  rw [known, read_bf]

private theorem frame (M : Algebra Word) (m n : Nat) (s : State Word) (g : Nat)
    (axes : Axes m n s) (r : RegionName)
    (outside : r ≠ "vbmm_4" ∨ ∀ j : TileIndex [m, n], 0 ≠ address g j) :
    (group_run M m n s g axes).val.mem r 0 = s.mem r 0 := by
  simp only [group_run]
  exact State.scatter_frame "vbmm_4" (address g) _ _ r 0
    (outside.imp_right (fun h j _ => h j)) _

private structure Progress (g : Nat) (s : State Word) : Prop where
  axes : Axes 256 128 s
  read : s.mem "vmul_22" 0 = nan
  result : g > 0 → s.mem "vbmm_4" 0 = nan

attribute [local irreducible] group_run in
private theorem advance (M : Algebra Word) (g : Nat) (s : State Word) (live : g < 8)
    (known : Progress g s) :
    ∃ t, Trace (model M) limits (groupCode 256 128) (s.setReg "r87_group" .nat [] (fun _ => g)) t ∧
      Progress (g + 1) t := by
  let t := group_run M 256 128 s g known.axes
  refine ⟨t.val, ⟨t.property, group_safe M 256 128 s g known.axes limits
    (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    keep_axes M 256 128 s g known.axes, ?_, ?_⟩
  · exact (frame M 256 128 s g known.axes "vmul_22" (Or.inl (by decide))).trans known.read
  · intro _
    by_cases initial : g = 0
    · subst g
      exact first_word M 256 128 s known.axes (by decide) (by decide) (by decide) known.read
    · have disjoint (i : TileIndex [256, 128]) : 0 ≠ address g i := by unfold address; omega
      exact (frame M 256 128 s g known.axes "vbmm_4" (Or.inr disjoint)).trans (known.result (by omega))

attribute [local irreducible] prepare group_run Kernels.original in
theorem execute (M : Algebra Word) (s : State Word) (known : s.mem "vmul_22" 0 = nan) :
    ∃ t, Trace (model M) limits (Kernels.original.surfaceBody.drop 452 |>.take 4) s t ∧
      t.mem "vbmm_4" 0 = nan := by
  let a := prepare M 256 128 s
  have start : Trace (model M) limits (axesCode 256 128) s a.val :=
    ⟨a.property, prepare_safe M 256 128 s limits⟩
  have input : a.val.mem "vmul_22" 0 = nan :=
    (preserved (model M) "vmul_22" 0 _ (by decide +kernel) s a.val a.property).trans known
  obtain ⟨t, tail, words⟩ := indexed_loop (model M) limits "r87_group" 8 (groupCode 256 128)
    Progress a.val ⟨axes_ready M 256 128 s, input, fun impossible => (Nat.lt_irrefl 0 impossible).elim⟩ (advance M)
  have ran : Trace (model M) limits (code 256 128).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran source, words.result (by decide)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceHeadDot
