import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev limits := BufferBounds.bounds

namespace Keys

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r60_row = tl.arange($(rows))
    r60_col = tl.arange($(cols))
    r60_lane = tl.arange($(256))
    for r60_group in range($(1)) {
      r60_left = tl.load($(candidate_vto_copy_23_ptr) + ((((((r60_row[:, None] * $(256)) + r60_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r60_row[:, None] * $(256)) + r60_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r60_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r60_lane[:, None] * $(1024)) + r60_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r60_lane[:, None] * $(1024)) + r60_col[None, :]) % $(128)) * $(256)) + ((((r60_lane[:, None] * $(1024)) + r60_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r60_value = tl.dot(r60_left, r60_right)
      r60_value = r60_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r60_group * $(131072)) + (r60_row[:, None] * $(1024)) + r60_col[None, :]), r60_value)
    }
  }

theorem source (shifted : Bool) :
    (code 128 1024).surfaceBody = ((SourceLayout.candidateBody shifted).drop 311).take 4 := by
  cases shifted <;> rfl
def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r60_group" (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r60_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r60_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r60_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r60_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤1024) (groupZero : group = 0)
    (source0 : 32768≤b "candidate_vto_copy_23") (source1 : 524288≤b "candidate_vto_copy_5") (out : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r60_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  subst group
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


private def address {rows cols : Nat} (p : TileIndex [rows, cols]) : Nat :=
  p.1.val * 1024 + p.2.1.val

private theorem injective_address (rows cols : Nat) (fit : cols ≤ 1024) :
    Function.Injective (@address rows cols) := by
  intro p q e
  have hp := p.2.1.isLt
  have hq := q.2.1.isLt
  unfold address at e
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def columnWord (c : Nat) : FP.Value .bf16 := headLane Bool.false (decide (c % 128 = 0))

private theorem words (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024)
    (inputs : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16)))
    (i : TileIndex [rows, cols]) :
    (group_run M rows cols s 0 axes).val.mem "candidate_vbmm_2" (address i) = bf (columnWord i.2.1.val) := by
  simp only [group_run, Nat.zero_mul, Nat.zero_add]
  erw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_2" address _ _ i
    (injective_address rows cols colsFit)]
  try dsimp only
  have left (j : Fin 256) :
      (s.mem "candidate_vto_copy_23"
        ((i.1.val * 256 + j.val) / 256 % 128 * 256 + j.val % 256)).read .bf16 = store16 one16 := by
    have row := i.1.isLt
    have lane := j.isLt
    rw [inputs _ (by omega), read_bf]
  have right (j : Fin 256) :
      (s.mem "candidate_vto_copy_5"
        ((j.val * 1024 + i.2.1.val) / 128 % 8 * 65536 +
          (j.val * 1024 + i.2.1.val) % 128 * 256 +
          (j.val * 1024 + i.2.1.val) / 1024 % 256)).read .bf16 =
        store16 (headLane Bool.false (decide ((decide (i.2.1.val % 128 = 0)) = Bool.true ∧ j.val = 0))) := by
    let offset := (j.val * 1024 + i.2.1.val) / 128 % 8 * 65536 +
      (j.val * 1024 + i.2.1.val) % 128 * 256 + (j.val * 1024 + i.2.1.val) / 1024 % 256
    change (s.mem "candidate_vto_copy_5" offset).read .bf16 = _
    have col := i.2.1.isLt
    have lane := j.isLt
    have p : offset < 524288 := by dsimp [offset]; omega
    rw [weights _ p, read_bf]
    have block : (j.val * 1024 + i.2.1.val) / 128 = j.val * 8 + i.2.1.val / 128 := by
      omega
    have part : (j.val * 1024 + i.2.1.val) % 128 = i.2.1.val % 128 := by
      omega
    have reduction : (j.val * 1024 + i.2.1.val) / 1024 % 256 = j.val := by
      rw [show (j.val * 1024 + i.2.1.val) / 1024 = j.val by omega, Nat.mod_eq_of_lt lane]
    have head : (j.val * 8 + i.2.1.val / 128) % 8 = i.2.1.val / 128 := by
      omega
    have address : offset = i.2.1.val / 128 * 65536 + i.2.1.val % 128 * 256 + j.val := by
      dsimp only [offset]
      rw [block, head, part, reduction]
    have word : offset / 256 % 256 = i.2.1.val % 128 := by
      rw [address]
      omega
    have coefficient : offset % 256 = j.val := by
      rw [address]
      omega
    by_cases active : i.2.1.val % 128 = 0 ∧ j.val = 0
    · have selected : offset / 256 % 256 = 0 ∧ offset % 256 = 0 := by
        rw [word, coefficient]
        exact active
      rw [if_pos selected]
      have test : (decide (i.2.1.val % 128 = 0) = Bool.true ∧ j.val = 0) := by
        simpa only [decide_eq_true_eq] using active
      rw [decide_eq_true test]
      rfl
    · have unselected : ¬ (offset / 256 % 256 = 0 ∧ offset % 256 = 0) := by
        rw [word, coefficient]
        exact active
      rw [if_neg unselected]
      have test : ¬ (decide (i.2.1.val % 128 = 0) = Bool.true ∧ j.val = 0) := by
        simpa only [decide_eq_true_eq] using active
      rw [decide_eq_false test]
      rfl
  change _ = bf (headLane Bool.false (decide (i.2.1.val % 128 = 0)))
  apply head_projection_word M (by decide : 0 < 256) _ _ _ Bool.false (decide (i.2.1.val % 128 = 0))
  · exact left
  · simpa using right (0 : Fin 256)
  · intro j past
    simpa only [past, and_false, decide_false, headLane, Bool.false_eq_true, if_false] using right j

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16))
    (weight : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 311 |>.take 4) s t ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun i => bf (columnWord (i % 1024))) := by
  let a := prepare M 128 1024 s
  let axes := axes_ready M 128 1024 s
  let c := group_run M 128 1024 a.val 0 axes
  have setup : Trace (model M) limits (axesCode 128 1024) s a.val :=
    ⟨a.property, prepare_safe M 128 1024 s limits⟩
  have dot : Trace (model M) limits (groupCode 128 1024)
      (a.val.setReg "r60_group" .nat [] (fun _ => 0)) c.val :=
    ⟨c.property, group_safe M 128 1024 a.val 0 axes limits (by decide) (by decide) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 128 1024).surfaceBody s c.val := by
    rw [partition]
    exact setup.concat (single_loop (model M) limits "r60_group" _ a.val c.val dot)
  have mem : a.val.mem = s.mem := by unfold a prepare; rfl
  have left : MemoryAs a.val "candidate_vto_copy_23" 32768 (fun _ => bf one16) := by
    intro i h
    change a.val.mem "candidate_vto_copy_23" i = _
    rw [mem]
    exact input i h
  have right : MemoryAs a.val "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16)) := by
    intro i h
    change a.val.mem "candidate_vto_copy_5" i = _
    rw [mem]
    exact weight i h
  have stored (coord : TileIndex [128, 1024]) :
      c.val.mem "candidate_vbmm_2" (address coord) = bf (columnWord coord.2.1.val) :=
    words M 128 1024 a.val axes (by decide) (by decide) left right coord
  exact ⟨c.val, pin ran (source shifted), flattenWords "candidate_vbmm_2" c.val (by decide)
    (fun j : Fin 1024 => bf (columnWord j.val)) stored⟩

#axiomsClean source
#axiomsClean injective_address
#axiomsClean words
#axiomsClean execute

end Keys

namespace Values

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r61_row = tl.arange($(rows))
    r61_col = tl.arange($(cols))
    r61_lane = tl.arange($(256))
    for r61_group in range($(1)) {
      r61_left = tl.load($(candidate_vto_copy_23_ptr) + ((((((r61_row[:, None] * $(256)) + r61_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r61_row[:, None] * $(256)) + r61_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r61_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r61_lane[:, None] * $(1024)) + r61_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r61_lane[:, None] * $(1024)) + r61_col[None, :]) % $(128)) * $(256)) + ((((r61_lane[:, None] * $(1024)) + r61_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r61_value = tl.dot(r61_left, r61_right)
      r61_value = r61_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r61_group * $(131072)) + (r61_row[:, None] * $(1024)) + r61_col[None, :]), r61_value)
    }
  }

theorem source (shifted : Bool) :
    (code 128 1024).surfaceBody = ((SourceLayout.candidateBody shifted).drop 315).take 4 := by
  cases shifted <;> rfl
def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r61_group" (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r61_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r61_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r61_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r61_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤1024) (groupZero : group = 0)
    (source0 : 32768≤b "candidate_vto_copy_23") (source1 : 524288≤b "candidate_vto_copy_5") (out : 131072≤b "candidate_vbmm_3") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r61_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  subst group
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


private def address {rows cols : Nat} (p : TileIndex [rows, cols]) : Nat :=
  p.1.val * 1024 + p.2.1.val

private theorem injective_address (rows cols : Nat) (fit : cols ≤ 1024) :
    Function.Injective (@address rows cols) := by
  intro p q e
  have hp := p.2.1.isLt
  have hq := q.2.1.isLt
  unfold address at e
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def columnWord (c : Nat) : FP.Value .bf16 := plus16

private theorem words (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024)
    (inputs : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16)))
    (i : TileIndex [rows, cols]) :
    (group_run M rows cols s 0 axes).val.mem "candidate_vbmm_3" (address i) = bf (columnWord i.2.1.val) := by
  simp only [group_run, Nat.zero_mul, Nat.zero_add]
  erw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_3" address _ _ i
    (injective_address rows cols colsFit)]
  try dsimp only
  have left (j : Fin 256) :
      (s.mem "candidate_vto_copy_23"
        ((i.1.val * 256 + j.val) / 256 % 128 * 256 + j.val % 256)).read .bf16 = store16 one16 := by
    have row := i.1.isLt
    have lane := j.isLt
    rw [inputs _ (by omega), read_bf]
  have right (j : Fin 256) :
      (s.mem "candidate_vto_copy_5"
        ((j.val * 1024 + i.2.1.val) / 128 % 8 * 65536 +
          (j.val * 1024 + i.2.1.val) % 128 * 256 +
          (j.val * 1024 + i.2.1.val) / 1024 % 256 + 32768)).read .bf16 =
        store16 (headLane Bool.false (decide ((Bool.false) = Bool.true ∧ j.val = 0))) := by
    let offset := (j.val * 1024 + i.2.1.val) / 128 % 8 * 65536 +
      (j.val * 1024 + i.2.1.val) % 128 * 256 + (j.val * 1024 + i.2.1.val) / 1024 % 256 + 32768
    change (s.mem "candidate_vto_copy_5" offset).read .bf16 = _
    have col := i.2.1.isLt
    have lane := j.isLt
    have p : offset < 524288 := by dsimp [offset]; omega
    rw [weights _ p, read_bf]
    have block : (j.val * 1024 + i.2.1.val) / 128 = j.val * 8 + i.2.1.val / 128 := by
      omega
    have part : (j.val * 1024 + i.2.1.val) % 128 = i.2.1.val % 128 := by
      omega
    have reduction : (j.val * 1024 + i.2.1.val) / 1024 % 256 = j.val := by
      rw [show (j.val * 1024 + i.2.1.val) / 1024 = j.val by omega, Nat.mod_eq_of_lt lane]
    have head : (j.val * 8 + i.2.1.val / 128) % 8 = i.2.1.val / 128 := by
      omega
    have address : offset = i.2.1.val / 128 * 65536 + i.2.1.val % 128 * 256 + j.val + 32768 := by
      dsimp only [offset]
      rw [block, head, part, reduction]
    have word : offset / 256 % 256 = i.2.1.val % 128 + 128 := by
      rw [address]
      omega
    have unselected : ¬ (offset / 256 % 256 = 0 ∧ offset % 256 = 0) := by
      rw [word]
      omega
    rw [if_neg unselected]
    rfl
  change _ = bf (headLane Bool.false (Bool.false))
  apply head_projection_word M (by decide : 0 < 256) _ _ _ Bool.false (Bool.false)
  · exact left
  · simpa using right (0 : Fin 256)
  · intro j past
    simpa only [past, and_false, decide_false, headLane, Bool.false_eq_true, if_false] using right j

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16))
    (weight : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 315 |>.take 4) s t ∧
      MemoryAs t "candidate_vbmm_3" 131072 (fun i => bf (columnWord (i % 1024))) := by
  let a := prepare M 128 1024 s
  let axes := axes_ready M 128 1024 s
  let c := group_run M 128 1024 a.val 0 axes
  have setup : Trace (model M) limits (axesCode 128 1024) s a.val :=
    ⟨a.property, prepare_safe M 128 1024 s limits⟩
  have dot : Trace (model M) limits (groupCode 128 1024)
      (a.val.setReg "r61_group" .nat [] (fun _ => 0)) c.val :=
    ⟨c.property, group_safe M 128 1024 a.val 0 axes limits (by decide) (by decide) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (model M) limits (code 128 1024).surfaceBody s c.val := by
    rw [partition]
    exact setup.concat (single_loop (model M) limits "r61_group" _ a.val c.val dot)
  have mem : a.val.mem = s.mem := by unfold a prepare; rfl
  have left : MemoryAs a.val "candidate_vto_copy_23" 32768 (fun _ => bf one16) := by
    intro i h
    change a.val.mem "candidate_vto_copy_23" i = _
    rw [mem]
    exact input i h
  have right : MemoryAs a.val "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16)) := by
    intro i h
    change a.val.mem "candidate_vto_copy_5" i = _
    rw [mem]
    exact weight i h
  have stored (coord : TileIndex [128, 1024]) :
      c.val.mem "candidate_vbmm_3" (address coord) = bf (columnWord coord.2.1.val) :=
    words M 128 1024 a.val axes (by decide) (by decide) left right coord
  exact ⟨c.val, pin ran (source shifted), flattenWords "candidate_vbmm_3" c.val (by decide)
    (fun j : Fin 1024 => bf (columnWord j.val)) stored⟩

#axiomsClean source
#axiomsClean injective_address
#axiomsClean words
#axiomsClean execute

end Values

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts
