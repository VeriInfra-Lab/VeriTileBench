import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierQueryAdjoint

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

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vmul_26 : RegionName := "candidate_vmul_26"
  let candidate_vto_copy_29 : RegionName := "candidate_vto_copy_29"
  let candidate_vbmm_15 : RegionName := "candidate_vbmm_15"
  triton {
    r103_row = tl.arange($(rows))
    r103_col = tl.arange($(cols))
    r103_lane = tl.arange($(128))
    for r103_group in range($(8)) {
      r103_left = tl.load($(candidate_vmul_26) + (((((((r103_group % $(8)) * $(16384)) + (r103_row[:, None] * $(128)) + r103_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r103_group % $(8)) * $(16384)) + (r103_row[:, None] * $(128)) + r103_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r103_group % $(8)) * $(16384)) + (r103_row[:, None] * $(128)) + r103_lane[None, :]) % $(128))), dtype=tl.float32)
      r103_right = tl.load($(candidate_vto_copy_29) + (((((((r103_group % $(8)) * $(24576)) + (r103_col[None, :] * $(128)) + r103_lane[:, None]) / $(24576)) % $(8)) * $(24576)) + (((((r103_group % $(8)) * $(24576)) + (r103_col[None, :] * $(128)) + r103_lane[:, None]) % $(128)) * $(192)) + (((((r103_group % $(8)) * $(24576)) + (r103_col[None, :] * $(128)) + r103_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r103_value = tl.dot(r103_left, r103_right)
      r103_value = r103_value.to(tl.float32)
      tl.store($(candidate_vbmm_15) + ((r103_group * $(24576)) + (r103_row[:, None] * $(192)) + r103_col[None, :]), r103_value)
    }
  }

theorem source :
    (code 128 192).surfaceBody = ((Kernels.candidate.surfaceBody).drop 534).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r103_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r103_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r103_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r103_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r103_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤192) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vmul_26") (source1 : 196608≤b "candidate_vto_copy_29") (out : 196608≤b "candidate_vbmm_15") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r103_group" .nat [] (fun _=>group)) := by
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
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody).drop 534 |>.take 4) s t := by
  let a := prepare M 128 192 s
  have start : Trace (model M) limits (axesCode 128 192) s a.val :=
    ⟨a.property, prepare_safe M 128 192 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (axes : Axes 128 192 p) :
      ∃ t, Trace (model M) limits (groupCode 128 192)
        (p.setReg "r103_group" .nat [] (fun _ => g)) t ∧ Axes 128 192 t := by
    let work := group_run M 128 192 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 128 192 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 192 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r103_group" 8 (groupCode 128 192)
    (fun _ => Axes 128 192) a.val (axes_ready M 128 192 s) each
  have ran : Trace (model M) limits (code 128 192).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source)⟩

#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierQueryAdjoint
