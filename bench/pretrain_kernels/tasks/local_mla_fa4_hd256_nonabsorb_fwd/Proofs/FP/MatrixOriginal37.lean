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

def widthOriginal37 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r37_row = tl.arange($(rows))
    r37_col = tl.arange($(cols))
    r37_lane = tl.arange($(256))
    r37_left = tl.load($(vto_copy_19_ptr) + ((((((r37_row[:, None] * $(256)) + r37_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r37_row[:, None] * $(256)) + r37_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r37_row[:, None] * $(256)) + r37_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r37_right = tl.load($(vto_copy_5_ptr) + (((r37_col[None, :] % $(3584)) * $(256)) + (r37_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r37_value = tl.dot(r37_left, r37_right)
    r37_value = r37_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r37_row[:, None] * $(3584)) + r37_col[None, :]), r37_value)
  }

theorem widthOriginal37_exact : widthOriginal37 256 3584=original37 := rfl

def startOriginal37 (rows cols : Nat) := (widthOriginal37 rows cols).surfaceBody.take 3

def bodyOriginal37 (rows cols : Nat) := (widthOriginal37 rows cols).surfaceBody.drop 3

theorem splitOriginal37 (rows cols : Nat) :
    (widthOriginal37 rows cols).surfaceBody = startOriginal37 rows cols ++ bodyOriginal37 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal37 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r37_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r37_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r37_lane"=some (fun i=>i.1.val)

def prepareOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal37 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal37 rows cols (prepareOriginal37 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal37,State.setReg]

theorem safePrepareOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal37 rows cols) s := by
  simp [startOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal37 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal37 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal37 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤3584)
    (source0 : 65536≤b "vto_copy_19") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal37 rows cols) s := by
  simp [bodyOriginal37,widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareOriginal37 workOriginal37 in
theorem phaseOriginal37At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤3584) (source0 : 65536≤b "vto_copy_19") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b (widthOriginal37 rows cols).surfaceBody s t := by
  let init := prepareOriginal37 rest rows cols s
  let axes := preparedOriginal37 rest rows cols s
  let work := workOriginal37 rest rows cols init.val axes
  have first : Trace (projectionModel rest) b (startOriginal37 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal37 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal37 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal37 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal37]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal37 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "vto_copy_19") (source1 : 917504≤b "vto_copy_5") (out : 917504≤b "vmm_3") :
    ∃ t, Trace (projectionModel rest) b original37.surfaceBody s t := by
  simpa only [widthOriginal37_exact] using phaseOriginal37At rest 256 3584 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal37
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
