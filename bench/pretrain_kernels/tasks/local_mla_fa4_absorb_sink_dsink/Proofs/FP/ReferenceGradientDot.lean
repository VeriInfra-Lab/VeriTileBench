import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientDot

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
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vmm_5_ptr : RegionName := "vmm_5"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(128))
    for r63_group in range($(16)) {
      r63_left = tl.load($(vmm_5_ptr) + (((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + ((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_right = tl.load($(vmm_3_ptr) + (((((((r63_group % $(16)) * $(16384)) + (r63_col[None, :] * $(128)) + r63_lane[:, None]) / $(131072)) % $(2)) * $(262144)) + ((((((r63_group % $(16)) * $(16384)) + (r63_col[None, :] * $(128)) + r63_lane[:, None]) / $(128)) % $(128)) * $(2048)) + ((((((r63_group % $(16)) * $(16384)) + (r63_col[None, :] * $(128)) + r63_lane[:, None]) / $(16384)) % $(8)) * $(256)) + ((((r63_group % $(16)) * $(16384)) + (r63_col[None, :] * $(128)) + r63_lane[:, None]) % $(128)) + $(128)), dtype=tl.bfloat16)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r63_group * $(16384)) + (r63_row[:, None] * $(128)) + r63_col[None, :]), r63_value)
    }
  }

theorem source :
    (code 128 128).surfaceBody = ((SourceLayout.original).drop 336).take 4 := by
  rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 16) (.constNat 1) (groupCode rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r63_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<16)
    (source0 : 262144≤b "vmm_5") (source1 : 524288≤b "vmm_3") (out : 262144≤b "vbmm_2") :
    Safety.traceSafeList (model rest) b (groupCode rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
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
    ∃ t, Trace (model M) limits ((SourceLayout.original).drop 336 |>.take 4) s t := by
  let a := prepare M 128 128 s
  have start : Trace (model M) limits (axesCode 128 128) s a.val :=
    ⟨a.property, prepare_safe M 128 128 s limits⟩
  have each (g : Nat) (p : State Word) (live : g < 16) (axes : Axes 128 128 p) :
      ∃ t, Trace (model M) limits (groupCode 128 128)
        (p.setReg "r63_group" .nat [] (fun _ => g)) t ∧ Axes 128 128 t := by
    let work := group_run M 128 128 p g axes
    exact ⟨work.val, ⟨work.property, group_safe M 128 128 p g axes limits
      (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 128 p g axes⟩
  obtain ⟨t, tail, _⟩ := indexed_loop (model M) limits "r63_group" 16 (groupCode 128 128)
    (fun _ => Axes 128 128) a.val (axes_ready M 128 128 s) each
  have ran : Trace (model M) limits (code 128 128).surfaceBody s t := by
    rw [partition]
    exact start.concat tail
  exact ⟨t, pin ran (source)⟩

#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientDot
