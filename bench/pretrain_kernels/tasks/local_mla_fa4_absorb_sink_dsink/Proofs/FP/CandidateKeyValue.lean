import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateKeyValue

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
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


private abbrev limits := BufferBounds.bounds

private theorem linear_memory {s : State Word} {region : RegionName} {words : Nat → Cell Word}
    (read : ∀ i : TileIndex [256, 1024],
      s.mem region (i.1.val * 1024 + i.2.1.val) = words i.2.1.val) :
    MemoryAs s region 262144 (fun i => words (i % 1024)) := by
  intro i live
  let cell : TileIndex [256, 1024] :=
    (⟨i / 1024, by omega⟩, ⟨i % 1024, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have address : cell.1.val * 1024 + cell.2.1.val = i := by
    dsimp [cell]
    omega
  exact (congrArg (s.mem region) address).symm.trans (read cell)

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

namespace Key

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r52_row = tl.arange($(rows))
    r52_col = tl.arange($(cols))
    r52_lane = tl.arange($(512))
    for r52_group in range($(1)) {
      r52_left = tl.load($(candidate_vto_copy_22_ptr) + ((((((((((r52_row[:, None] * $(512)) + r52_lane[None, :]) / $(512)) % $(256)) * $(512)) + (((r52_row[:, None] * $(512)) + r52_lane[None, :]) % $(512))) / $(65536)) % $(2)) * $(65536)) + ((((((r52_row[:, None] * $(512)) + r52_lane[None, :]) / $(512)) % $(256)) % $(128)) * $(512)) + (((r52_row[:, None] * $(512)) + r52_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r52_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r52_lane[:, None] * $(1024)) + r52_col[None, :]) / $(128)) % $(8)) * $(131072)) + ((((r52_lane[:, None] * $(1024)) + r52_col[None, :]) % $(128)) * $(512)) + ((((r52_lane[:, None] * $(1024)) + r52_col[None, :]) / $(1024)) % $(512))), dtype=tl.bfloat16)
      r52_value = tl.dot(r52_left, r52_right)
      r52_value = r52_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_4_ptr) + ((r52_group * $(262144)) + (r52_row[:, None] * $(1024)) + r52_col[None, :]), r52_value)
    }
  }

theorem source :
    (code 256 1024).surfaceBody = ((SourceLayout.candidate).drop 274).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r52_group" (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r52_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r52_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r52_lane"=some (fun i=>i.1.val)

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

private theorem prepare_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := rfl

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r52_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 131072≤b "candidate_vto_copy_22") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_4") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r52_group" .nat [] (fun _=>group)) := by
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


private def address (row col : Nat) := row * 1024 + col
private theorem address_injective (rows cols : Nat) (fit : cols ≤ 1024) :
    Function.Injective (fun i : TileIndex [rows, cols] => address i.1.val i.2.1.val) := by
  intro ⟨r, c, u⟩ ⟨r', c', u'⟩ equal
  have bounded := c.isLt
  have bounded' := c'.isLt
  change r.val * 1024 + c.val = r'.val * 1024 + c'.val at equal
  have sameRow : r = r' := Fin.ext (by omega)
  have sameCol : c = c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

def outputWord (i : Nat) : Cell Word :=
  bf (headLane Bool.false (decide (i % 128 = 0)))

private theorem at_cell (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows, cols]) :
    (group_run M rows cols s 0 axes).val.mem "candidate_vbmm_4" (address i.1.val i.2.1.val) =
      outputWord i.2.1.val := by
  simp only [group_run, address, Nat.zero_mul, Nat.zero_add]
  rw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_4"
    (fun j => j.1.val * 1024 + j.2.1.val) _ _ i (address_injective rows cols colsFit)]
  try dsimp only
  have rb := i.1.isLt
  have cb := i.2.1.isLt
  let leftIndex (l : Fin 512) := i.1.val * 512 + l.val
  let rightIndex (l : Fin 512) := l.val * 1024 + i.2.1.val
  have lhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_22"
        ((((leftIndex l / 512 % 256 * 512 + l.val % 512) / 65536) % 2) * 65536 +
          (leftIndex l / 512 % 128) * 512 + l.val % 512)).read .bf16 =
        store16 ScoreWitness.keyLatent := by
    have lb := l.isLt
    dsimp [leftIndex]
    rw [latent _ (by omega), read_bf]
  have rhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_5"
        (rightIndex l / 128 % 8 * 131072 + rightIndex l % 128 * 512 +
          rightIndex l / 1024 % 512 + 0)).read .bf16 =
        store16 (DotWords.keyWeight (decide (i.2.1.val % 128 = 0 ∧ l.val = 0))) := by
    let a := rightIndex l / 128 % 8 * 131072 + rightIndex l % 128 * 512 +
      rightIndex l / 1024 % 512 + 0
    have lb := l.isLt
    change (s.mem "candidate_vto_copy_5" a).read .bf16 = _
    have loc : a = i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 0 := by
      dsimp [a, rightIndex]
      omega
    rw [weight _ (by rw [loc]; omega),read_bf,loc]
    have choice :
        (i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 0) / 512 % 256 = 0 ∧
          (i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 0) % 512 = 0 ↔
          i.2.1.val % 128 = 0 ∧ l.val = 0 := by
      omega
    by_cases h : i.2.1.val % 128 = 0 ∧ l.val = 0
    · rw [if_pos (choice.mpr h), decide_eq_true h]
      rfl
    · rw [if_neg (fun selected => h (choice.mp selected)), decide_eq_false h]
      rfl
  unfold outputWord
  apply DotWords.projected_key M (show 0 < 512 by decide) _ _ _
  · intro l
    simpa only using lhs l
  · let j : Fin 512 := ⟨0, by decide⟩
    have word := rhs j
    simp only [j, Fin.val_mk, eq_self, and_true] at word
    simpa only [rightIndex, Prod.fst, Prod.snd, Nat.add_zero] using word
  · intro l nonzero
    have word := rhs l
    rw [decide_eq_false (fun selected : i.2.1.val % 128 = 0 ∧ l.val = 0 => nonzero selected.2)] at word
    simpa only [rightIndex, Prod.fst, Prod.snd, Nat.add_zero, DotWords.keyWeight,
      Bool.false_eq_true, if_false] using word

#axiomsClean address_injective
#axiomsClean at_cell

attribute [local irreducible] group_run in
private theorem observe_layout (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits (groupCode rows cols) (s.setReg "r52_group" .nat [] (fun _ => 0)) t ∧
      ∀ i : TileIndex [rows, cols],
        t.mem "candidate_vbmm_4" (address i.1.val i.2.1.val) = outputWord i.2.1.val := by
  let executed := group_run M rows cols s 0 axes
  have ran : Trace (model M) limits (groupCode rows cols) (s.setReg "r52_group" .nat [] (fun _ => 0))
      executed.val :=
    ⟨executed.property, group_safe M rows cols s 0 axes limits rowsFit colsFit (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨executed.val, ran, at_cell M rows cols s axes rowsFit colsFit latent weight⟩

#axiomsClean observe_layout

private theorem observe_group (M : Algebra Word) (s : State Word) (axes : Axes 256 1024 s)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits (groupCode 256 1024) (s.setReg "r52_group" .nat [] (fun _ => 0)) t ∧
      MemoryAs t "candidate_vbmm_4" 262144 (fun i => outputWord (i % 1024)) := by
  obtain ⟨t, ran, readback⟩ := observe_layout M 256 1024 s axes (Nat.le_refl _) (Nat.le_refl _) latent weight
  exact ⟨t, ran, linear_memory (s := t) (region := "candidate_vbmm_4") (words := outputWord) readback⟩

#axiomsClean observe_group

attribute [local irreducible] prepare group_run Kernels.candidate in
set_option maxRecDepth 4000 in
theorem execute (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 274).take 4) s t ∧
      MemoryAs t "candidate_vbmm_4" 262144 (fun i => outputWord (i % 1024)) := by
  let a := prepare M 256 1024 s
  have before : Trace (model M) limits (axesCode 256 1024) s a.val :=
    ⟨a.property, prepare_safe M 256 1024 s limits⟩
  have mem : a.val.mem = s.mem := prepare_mem M 256 1024 s
  have latentAtAxes : MemoryAs a.val "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent) :=
    fun i live => (congrArg (fun f => f "candidate_vto_copy_22" i) mem).trans (latent i live)
  have weightAtAxes : MemoryAs a.val "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16)) :=
    fun i live => (congrArg (fun f => f "candidate_vto_copy_5" i) mem).trans (weight i live)
  obtain ⟨t, dot, output⟩ := observe_group M a.val (axes_ready M 256 1024 s) latentAtAxes weightAtAxes
  have loop := single_loop (model M) limits "r52_group" _ _ _ dot
  exact ⟨t, pin (before.concat loop) ((partition 256 1024).symm.trans source), output⟩

#axiomsClean execute

end Key

namespace Value

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r53_row = tl.arange($(rows))
    r53_col = tl.arange($(cols))
    r53_lane = tl.arange($(512))
    for r53_group in range($(1)) {
      r53_left = tl.load($(candidate_vto_copy_22_ptr) + ((((((((((r53_row[:, None] * $(512)) + r53_lane[None, :]) / $(512)) % $(256)) * $(512)) + (((r53_row[:, None] * $(512)) + r53_lane[None, :]) % $(512))) / $(65536)) % $(2)) * $(65536)) + ((((((r53_row[:, None] * $(512)) + r53_lane[None, :]) / $(512)) % $(256)) % $(128)) * $(512)) + (((r53_row[:, None] * $(512)) + r53_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r53_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r53_lane[:, None] * $(1024)) + r53_col[None, :]) / $(128)) % $(8)) * $(131072)) + ((((r53_lane[:, None] * $(1024)) + r53_col[None, :]) % $(128)) * $(512)) + ((((r53_lane[:, None] * $(1024)) + r53_col[None, :]) / $(1024)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r53_value = tl.dot(r53_left, r53_right)
      r53_value = r53_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_5_ptr) + ((r53_group * $(262144)) + (r53_row[:, None] * $(1024)) + r53_col[None, :]), r53_value)
    }
  }

theorem source :
    (code 256 1024).surfaceBody = ((SourceLayout.candidate).drop 278).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r53_group" (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r53_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r53_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r53_lane"=some (fun i=>i.1.val)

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

private theorem prepare_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := rfl

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r53_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1024) (groupFit : group<1)
    (source0 : 131072≤b "candidate_vto_copy_22") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_5") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r53_group" .nat [] (fun _=>group)) := by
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


private def address (row col : Nat) := row * 1024 + col
private theorem address_injective (rows cols : Nat) (fit : cols ≤ 1024) :
    Function.Injective (fun i : TileIndex [rows, cols] => address i.1.val i.2.1.val) := by
  intro ⟨r, c, u⟩ ⟨r', c', u'⟩ equal
  have bounded := c.isLt
  have bounded' := c'.isLt
  change r.val * 1024 + c.val = r'.val * 1024 + c'.val at equal
  have sameRow : r = r' := Fin.ext (by omega)
  have sameCol : c = c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

def outputWord (i : Nat) : Cell Word :=
  bf (headLane Bool.false Bool.false)

private theorem at_cell (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [rows, cols]) :
    (group_run M rows cols s 0 axes).val.mem "candidate_vbmm_5" (address i.1.val i.2.1.val) =
      outputWord i.2.1.val := by
  simp only [group_run, address, Nat.zero_mul, Nat.zero_add]
  rw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_5"
    (fun j => j.1.val * 1024 + j.2.1.val) _ _ i (address_injective rows cols colsFit)]
  try dsimp only
  have rb := i.1.isLt
  have cb := i.2.1.isLt
  let leftIndex (l : Fin 512) := i.1.val * 512 + l.val
  let rightIndex (l : Fin 512) := l.val * 1024 + i.2.1.val
  have lhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_22"
        ((((leftIndex l / 512 % 256 * 512 + l.val % 512) / 65536) % 2) * 65536 +
          (leftIndex l / 512 % 128) * 512 + l.val % 512)).read .bf16 =
        store16 ScoreWitness.keyLatent := by
    have lb := l.isLt
    dsimp [leftIndex]
    rw [latent _ (by omega), read_bf]
  have rhs (l : Fin 512) :
      (s.mem "candidate_vto_copy_5"
        (rightIndex l / 128 % 8 * 131072 + rightIndex l % 128 * 512 +
          rightIndex l / 1024 % 512 + 65536)).read .bf16 =
        store16 (DotWords.keyWeight Bool.false) := by
    let a := rightIndex l / 128 % 8 * 131072 + rightIndex l % 128 * 512 +
      rightIndex l / 1024 % 512 + 65536
    have lb := l.isLt
    change (s.mem "candidate_vto_copy_5" a).read .bf16 = _
    have loc : a = i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 65536 := by
      dsimp [a, rightIndex]
      omega
    rw [weight _ (by rw [loc]; omega),read_bf,loc]
    have impossible : ¬
        ((i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 65536) / 512 % 256 = 0 ∧
          (i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + l.val + 65536) % 512 = 0) := by
      omega
    rw [if_neg impossible]
    rfl
  unfold outputWord
  apply DotWords.projected_key M (show 0 < 512 by decide) _ _ _
  · intro l
    simpa only using lhs l
  · simpa only [rightIndex, Prod.fst, Prod.snd] using rhs ⟨0, by decide⟩
  · intro l _
    simpa only [rightIndex, Prod.fst, Prod.snd, DotWords.keyWeight, Bool.false_eq_true, if_false] using rhs l

#axiomsClean address_injective
#axiomsClean at_cell

attribute [local irreducible] group_run in
private theorem observe_layout (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 1024)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits (groupCode rows cols) (s.setReg "r53_group" .nat [] (fun _ => 0)) t ∧
      ∀ i : TileIndex [rows, cols],
        t.mem "candidate_vbmm_5" (address i.1.val i.2.1.val) = outputWord i.2.1.val := by
  let executed := group_run M rows cols s 0 axes
  have ran : Trace (model M) limits (groupCode rows cols) (s.setReg "r53_group" .nat [] (fun _ => 0))
      executed.val :=
    ⟨executed.property, group_safe M rows cols s 0 axes limits rowsFit colsFit (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨executed.val, ran, at_cell M rows cols s axes rowsFit colsFit latent weight⟩

#axiomsClean observe_layout

private theorem observe_group (M : Algebra Word) (s : State Word) (axes : Axes 256 1024 s)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits (groupCode 256 1024) (s.setReg "r53_group" .nat [] (fun _ => 0)) t ∧
      MemoryAs t "candidate_vbmm_5" 262144 (fun i => outputWord (i % 1024)) := by
  obtain ⟨t, ran, readback⟩ := observe_layout M 256 1024 s axes (Nat.le_refl _) (Nat.le_refl _) latent weight
  exact ⟨t, ran, linear_memory (s := t) (region := "candidate_vbmm_5") (words := outputWord) readback⟩

#axiomsClean observe_group

attribute [local irreducible] prepare group_run Kernels.candidate in
set_option maxRecDepth 4000 in
theorem execute (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weight : MemoryAs s "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidate.drop 278).take 4) s t ∧
      MemoryAs t "candidate_vbmm_5" 262144 (fun i => outputWord (i % 1024)) := by
  let a := prepare M 256 1024 s
  have before : Trace (model M) limits (axesCode 256 1024) s a.val :=
    ⟨a.property, prepare_safe M 256 1024 s limits⟩
  have mem : a.val.mem = s.mem := prepare_mem M 256 1024 s
  have latentAtAxes : MemoryAs a.val "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent) :=
    fun i live => (congrArg (fun f => f "candidate_vto_copy_22" i) mem).trans (latent i live)
  have weightAtAxes : MemoryAs a.val "candidate_vto_copy_5" 1048576 (fun a =>
      bf (if a / 512 % 256 = 0 ∧ a % 512 = 0 then ScoreWitness.keyWeight else plus16)) :=
    fun i live => (congrArg (fun f => f "candidate_vto_copy_5" i) mem).trans (weight i live)
  obtain ⟨t, dot, output⟩ := observe_group M a.val (axes_ready M 256 1024 s) latentAtAxes weightAtAxes
  have loop := single_loop (model M) limits "r53_group" _ _ _ dot
  exact ⟨t, pin (before.concat loop) ((partition 256 1024).symm.trans source), output⟩

#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
