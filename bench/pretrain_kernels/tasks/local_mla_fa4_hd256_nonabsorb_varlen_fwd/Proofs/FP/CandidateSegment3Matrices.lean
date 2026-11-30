import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment3Matrices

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

private abbrev limits := ProjectionPrefix.bounds


namespace Score

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  triton {
    r90_row = tl.arange($(rows))
    r90_col = tl.arange($(cols))
    r90_lane = tl.arange($(256))
    for r90_group in range($(8)) {
      r90_left = tl.load($(candidate_vto_copy_28_ptr) + (((((((r90_group % $(8)) * $(16384)) + (r90_row[:, None] * $(256)) + r90_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r90_group % $(8)) * $(16384)) + (r90_row[:, None] * $(256)) + r90_lane[None, :]) / $(256)) % $(64)) * $(256)) + ((((r90_group % $(8)) * $(16384)) + (r90_row[:, None] * $(256)) + r90_lane[None, :]) % $(256))), dtype=tl.float32)
      r90_right = tl.load($(candidate_vto_copy_29_ptr) + (((((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(64)) + r90_col[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(64)) + r90_col[None, :]) % $(64)) * $(256)) + (((((r90_group % $(8)) * $(16384)) + (r90_lane[:, None] * $(64)) + r90_col[None, :]) / $(64)) % $(256))), dtype=tl.float32)
      r90_value = tl.dot(r90_left, r90_right)
      r90_value = r90_value.to(tl.float32)
      tl.store($(candidate_vbmm_6_ptr) + ((r90_group * $(4096)) + (r90_row[:, None] * $(64)) + r90_col[None, :]), r90_value)
    }
  }

theorem source :
    (code 64 64).surfaceBody = ((Kernels.candidate.surfaceBody).drop 460).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r90_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r90_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r90_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r90_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r90_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤64) (colsFit : cols≤64) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_28") (source1 : 131072≤b "candidate_vto_copy_29") (out : 32768≤b "candidate_vbmm_6") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r90_group" .nat [] (fun _=>group)) := by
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
theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody).drop 460 |>.take 4) s t := by
  let a := prepare M 64 64 s
  have start : Trace (model M) limits (axesCode 64 64) s a.val :=
    ⟨a.property, prepare_safe M 64 64 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 64 64 p) :
      ∃ t, Trace (model M) limits (groupCode 64 64)
        (p.setReg "r90_group" .nat [] (fun _ => g)) t ∧ Axes 64 64 t := by
    let work := group_run M 64 64 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 64 64 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 64 64 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r90_group" 8 (groupCode 64 64)
    (fun _ => Axes 64 64) a.val (axes_ready M 64 64 s) each
  have ran : Trace (model M) limits (code 64 64).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source)⟩

#axiomsClean source
#axiomsClean execute

end Score

namespace Value

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  triton {
    r98_row = tl.arange($(rows))
    r98_col = tl.arange($(cols))
    r98_lane = tl.arange($(64))
    for r98_group in range($(8)) {
      r98_left = tl.load($(candidate_vto_copy_30_ptr) + (((((((r98_group % $(8)) * $(4096)) + (r98_row[:, None] * $(64)) + r98_lane[None, :]) / $(4096)) % $(8)) * $(4096)) + ((((((r98_group % $(8)) * $(4096)) + (r98_row[:, None] * $(64)) + r98_lane[None, :]) / $(64)) % $(64)) * $(64)) + ((((r98_group % $(8)) * $(4096)) + (r98_row[:, None] * $(64)) + r98_lane[None, :]) % $(64))), dtype=tl.bfloat16)
      r98_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(256)) + r98_col[None, :]) / $(256)) % $(64)) * $(2048)) + ((((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(256)) + r98_col[None, :]) / $(16384)) % $(8)) * $(256)) + ((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(256)) + r98_col[None, :]) % $(256)) + $(131072)), dtype=tl.bfloat16)
      r98_value = tl.dot(r98_left, r98_right)
      r98_value = r98_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_7_ptr) + ((r98_group * $(16384)) + (r98_row[:, None] * $(256)) + r98_col[None, :]), r98_value)
    }
  }

theorem source :
    (code 64 256).surfaceBody = ((Kernels.candidate.surfaceBody).drop 502).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r98_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r98_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r98_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r98_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r98_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤64) (colsFit : cols≤256) (groupFit : group<8)
    (source0 : 32768≤b "candidate_vto_copy_30") (source1 : 262144≤b "candidate_vbmm_1") (out : 131072≤b "candidate_vbmm_7") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r98_group" .nat [] (fun _=>group)) := by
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
theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody).drop 502 |>.take 4) s t := by
  let a := prepare M 64 256 s
  have start : Trace (model M) limits (axesCode 64 256) s a.val :=
    ⟨a.property, prepare_safe M 64 256 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 64 256 p) :
      ∃ t, Trace (model M) limits (groupCode 64 256)
        (p.setReg "r98_group" .nat [] (fun _ => g)) t ∧ Axes 64 256 t := by
    let work := group_run M 64 256 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 64 256 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 64 256 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r98_group" 8 (groupCode 64 256)
    (fun _ => Axes 64 256) a.val (axes_ready M 64 256 s) each
  have ran : Trace (model M) limits (code 64 256).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source)⟩

#axiomsClean source
#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment3Matrices
