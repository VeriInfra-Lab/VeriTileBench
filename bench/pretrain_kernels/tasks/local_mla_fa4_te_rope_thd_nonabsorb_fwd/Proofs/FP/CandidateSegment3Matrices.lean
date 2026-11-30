import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment3Matrices

open VeriTile Triton FP.Structural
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

private abbrev limits := BufferBounds.bounds


namespace Score

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vbmm_8_ptr : RegionName := "candidate_vbmm_8"
  triton {
    r88_row = tl.arange($(rows))
    r88_col = tl.arange($(cols))
    r88_lane = tl.arange($(192))
    for r88_group in range($(8)) {
      r88_left = tl.load($(candidate_vto_copy_34_ptr) + (((((((r88_group % $(8)) * $(12288)) + (r88_row[:, None] * $(192)) + r88_lane[None, :]) / $(12288)) % $(8)) * $(12288)) + ((((((r88_group % $(8)) * $(12288)) + (r88_row[:, None] * $(192)) + r88_lane[None, :]) / $(192)) % $(64)) * $(192)) + ((((r88_group % $(8)) * $(12288)) + (r88_row[:, None] * $(192)) + r88_lane[None, :]) % $(192))), dtype=tl.float32)
      r88_right = tl.load($(candidate_vto_copy_35_ptr) + (((((((r88_group % $(8)) * $(12288)) + (r88_lane[:, None] * $(64)) + r88_col[None, :]) / $(12288)) % $(8)) * $(12288)) + (((((r88_group % $(8)) * $(12288)) + (r88_lane[:, None] * $(64)) + r88_col[None, :]) % $(64)) * $(192)) + (((((r88_group % $(8)) * $(12288)) + (r88_lane[:, None] * $(64)) + r88_col[None, :]) / $(64)) % $(192))), dtype=tl.float32)
      r88_value = tl.dot(r88_left, r88_right)
      r88_value = r88_value.to(tl.float32)
      tl.store($(candidate_vbmm_8_ptr) + ((r88_group * $(4096)) + (r88_row[:, None] * $(64)) + r88_col[None, :]), r88_value)
    }
  }

theorem source (shifted : Bool) :
    (code 64 64).surfaceBody = ((SourceLayout.candidateBody shifted).drop 451).take 4 := by
  cases shifted <;> rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r88_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r88_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r88_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r88_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r88_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤64) (colsFit : cols≤64) (groupFit : group<8)
    (source0 : 98304≤b "candidate_vto_copy_34") (source1 : 98304≤b "candidate_vto_copy_35") (out : 32768≤b "candidate_vbmm_8") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r88_group" .nat [] (fun _=>group)) := by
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



attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 451 |>.take 4) s t := by
  let a := prepare M 64 64 s
  have start : Trace (model M) limits (axesCode 64 64) s a.val :=
    ⟨a.property, prepare_safe M 64 64 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 64 64 p) :
      ∃ t, Trace (model M) limits (groupCode 64 64)
        (p.setReg "r88_group" .nat [] (fun _ => g)) t ∧ Axes 64 64 t := by
    let work := group_run M 64 64 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 64 64 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 64 64 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r88_group" 8 (groupCode 64 64)
    (fun _ => Axes 64 64) a.val (axes_ready M 64 64 s) each
  have ran : Trace (model M) limits (code 64 64).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Score

namespace Value

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vbmm_9_ptr : RegionName := "candidate_vbmm_9"
  triton {
    r96_row = tl.arange($(rows))
    r96_col = tl.arange($(cols))
    r96_lane = tl.arange($(64))
    for r96_group in range($(8)) {
      r96_left = tl.load($(candidate_vto_copy_36_ptr) + (((((((r96_group % $(8)) * $(4096)) + (r96_row[:, None] * $(64)) + r96_lane[None, :]) / $(4096)) % $(8)) * $(4096)) + ((((((r96_group % $(8)) * $(4096)) + (r96_row[:, None] * $(64)) + r96_lane[None, :]) / $(64)) % $(64)) * $(64)) + ((((r96_group % $(8)) * $(4096)) + (r96_row[:, None] * $(64)) + r96_lane[None, :]) % $(64))), dtype=tl.bfloat16)
      r96_right = tl.load($(candidate_vbmm_3_ptr) + (((((((r96_group % $(8)) * $(8192)) + (r96_lane[:, None] * $(128)) + r96_col[None, :]) / $(128)) % $(64)) * $(1024)) + ((((((r96_group % $(8)) * $(8192)) + (r96_lane[:, None] * $(128)) + r96_col[None, :]) / $(8192)) % $(8)) * $(128)) + ((((r96_group % $(8)) * $(8192)) + (r96_lane[:, None] * $(128)) + r96_col[None, :]) % $(128)) + $(65536)), dtype=tl.bfloat16)
      r96_value = tl.dot(r96_left, r96_right)
      r96_value = r96_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_9_ptr) + ((r96_group * $(8192)) + (r96_row[:, None] * $(128)) + r96_col[None, :]), r96_value)
    }
  }

theorem source (shifted : Bool) :
    (code 64 128).surfaceBody = ((SourceLayout.candidateBody shifted).drop 493).take 4 := by
  cases shifted <;> rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r96_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r96_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r96_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r96_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r96_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤64) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 32768≤b "candidate_vto_copy_36") (source1 : 131072≤b "candidate_vbmm_3") (out : 65536≤b "candidate_vbmm_9") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r96_group" .nat [] (fun _=>group)) := by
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



attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 493 |>.take 4) s t := by
  let a := prepare M 64 128 s
  have start : Trace (model M) limits (axesCode 64 128) s a.val :=
    ⟨a.property, prepare_safe M 64 128 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 64 128 p) :
      ∃ t, Trace (model M) limits (groupCode 64 128)
        (p.setReg "r96_group" .nat [] (fun _ => g)) t ∧ Axes 64 128 t := by
    let work := group_run M 64 128 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 64 128 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 64 128 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r96_group" 8 (groupCode 64 128)
    (fun _ => Axes 64 128) a.val (axes_ready M 64 128 s) each
  have ran : Trace (model M) limits (code 64 128).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source shifted)⟩

#axiomsClean source
#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment3Matrices
