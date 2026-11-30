import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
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

def widthOriginal27 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r27_row = tl.arange($(rows))
    r27_col = tl.arange($(cols))
    r27_lane = tl.arange($(256))
    r27_left = tl.load($(vto_copy_17_ptr) + ((((((r27_row[:, None] * $(256)) + r27_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r27_row[:, None] * $(256)) + r27_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r27_row[:, None] * $(256)) + r27_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r27_right = tl.load($(vto_copy_2_ptr) + (((r27_col[None, :] % $(2048)) * $(256)) + (r27_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r27_value = tl.dot(r27_left, r27_right)
    r27_value = r27_value.to(tl.bfloat16)
    tl.store($(vmm_1_ptr) + ((r27_row[:, None] * $(2048)) + r27_col[None, :]), r27_value)
  }

theorem widthOriginal27_exact : widthOriginal27 256 2048=original27 := rfl

def startOriginal27 (rows cols : Nat) := (widthOriginal27 rows cols).surfaceBody.take 3

def bodyOriginal27 (rows cols : Nat) := (widthOriginal27 rows cols).surfaceBody.drop 3

theorem splitOriginal27 (rows cols : Nat) :
    (widthOriginal27 rows cols).surfaceBody = startOriginal27 rows cols ++ bodyOriginal27 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal27 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r27_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r27_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r27_lane"=some (fun i=>i.1.val)

def prepareOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal27 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal27,widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal27 rows cols (prepareOriginal27 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal27,State.setReg]

theorem safePrepareOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal27 rows cols) s := by
  simp [startOriginal27,widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal27 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal27 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal27,widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal27 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤2048)
    (source0 : 65536≤b "vto_copy_17") (source1 : 524288≤b "vto_copy_2") (out : 524288≤b "vmm_1") :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal27 rows cols) s := by
  simp [bodyOriginal27,widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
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

attribute [local irreducible] prepareOriginal27 workOriginal27 in
theorem phaseOriginal27At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤2048) (source0 : 65536≤b "vto_copy_17") (source1 : 524288≤b "vto_copy_2") (out : 524288≤b "vmm_1") :
    ∃ t, Trace (projectionModel rest) b (widthOriginal27 rows cols).surfaceBody s t := by
  let init := prepareOriginal27 rest rows cols s
  let axes := preparedOriginal27 rest rows cols s
  let work := workOriginal27 rest rows cols init.val axes
  have first : Trace (projectionModel rest) b (startOriginal27 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal27 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal27 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal27 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal27]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal27 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "vto_copy_17") (source1 : 524288≤b "vto_copy_2") (out : 524288≤b "vmm_1") :
    ∃ t, Trace (projectionModel rest) b original27.surfaceBody s t := by
  simpa only [widthOriginal27_exact] using phaseOriginal27At rest 256 2048 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal27
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
