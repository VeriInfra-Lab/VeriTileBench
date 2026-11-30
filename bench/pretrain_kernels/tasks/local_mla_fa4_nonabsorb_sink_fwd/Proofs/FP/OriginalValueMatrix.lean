import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def widthOriginal60 (rows cols : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(128))
    for r63_group in range($(16)) {
      r63_left = tl.load($(vto_copy_23_ptr) + (((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(131072)) % $(2)) * $(132096)) + ((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(16384)) % $(8)) * $(16512)) + ((((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) / $(128)) % $(128)) * $(129)) + ((((r63_group % $(16)) * $(16384)) + (r63_row[:, None] * $(128)) + r63_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r63_right = tl.load($(vmm_3_ptr) + (((((((r63_group % $(16)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(131072)) % $(2)) * $(262144)) + ((((((r63_group % $(16)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(128)) % $(128)) * $(2048)) + ((((((r63_group % $(16)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) / $(16384)) % $(8)) * $(256)) + ((((r63_group % $(16)) * $(16384)) + (r63_lane[:, None] * $(128)) + r63_col[None, :]) % $(128)) + $(128)), dtype=tl.bfloat16)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.bfloat16)
      tl.store($(vbmm_1_ptr) + ((r63_group * $(16384)) + (r63_row[:, None] * $(128)) + r63_col[None, :]), r63_value)
    }
  }

theorem widthOriginal60_exact : (widthOriginal60 128 128).surfaceBody =
    StageSources.originalStages[63]! := rfl

def startOriginal60 (rows cols : Nat) := (widthOriginal60 rows cols).surfaceBody.take 3

def bodyOriginal60 (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal60 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal60 (rows cols : Nat) :
    (widthOriginal60 rows cols).surfaceBody = startOriginal60 rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 16) (.constNat 1) (bodyOriginal60 rows cols)] := rfl

structure AxesOriginal60 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r63_lane"=some (fun i=>i.1.val)

def prepareOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal60 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal60,widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal60 rows cols (prepareOriginal60 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal60,State.setReg]

theorem safePrepareOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal60 rows cols) s := by
  simp [startOriginal60,widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal60 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal60,widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<16)
    (source0 : 264192≤b "vto_copy_23") (source1 : 524288≤b "vmm_3") (out : 262144≤b "vbmm_1") :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal60 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal60,widthOriginal60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem stableAxesOriginal60 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal60 rows cols s) :
    AxesOriginal60 rows cols (workOriginal60 rest rows cols s group axes).val := by
  constructor <;> simp [workOriginal60,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareOriginal60 workOriginal60 in
theorem phaseOriginal60At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤128) (source0 : 264192≤b "vto_copy_23") (source1 : 524288≤b "vmm_3") (out : 262144≤b "vbmm_1") :
    ∃ t, Trace (projectionModel rest) b (widthOriginal60 rows cols).surfaceBody s t := by
  let init := prepareOriginal60 rest rows cols s
  have first : Trace (projectionModel rest) b (startOriginal60 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal60 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<16) (axes : AxesOriginal60 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyOriginal60 rows cols) (a.setReg "r63_group" .nat [] (fun _=>group)) t ∧ AxesOriginal60 rows cols t := by
    let work := workOriginal60 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkOriginal60 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesOriginal60 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r63_group" 16 (bodyOriginal60 rows cols) (AxesOriginal60 rows cols) each init.val (preparedOriginal60 rest rows cols s)
  rw [splitOriginal60]
  exact ⟨t,first.concat body⟩

theorem phaseOriginal60 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 264192≤b "vto_copy_23") (source1 : 524288≤b "vmm_3") (out : 262144≤b "vbmm_1") :
    ∃ t, Trace (projectionModel rest) b (StageSources.originalStages[63]!) s t := by
  simpa only [widthOriginal60_exact] using phaseOriginal60At rest 128 128 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal60
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkValueOutput
