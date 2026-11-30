import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model sum_fp32 sum_real max_fp32 max_real indexed_max argmax compare_lt)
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

def widthOriginal32 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r32_row = tl.arange($(rows))
    r32_col = tl.arange($(cols))
    r32_lane = tl.arange($(320))
    r32_left = tl.load($(vto_copy_3_ptr) + (((r32_lane[None, :] % $(320)) * $(1024)) + (r32_row[:, None] % $(1024))), dtype=tl.bfloat16)
    r32_right = tl.load($(input0_ptr) + (((r32_lane[:, None] % $(320)) * $(64)) + (r32_col[None, :] % $(64))), dtype=tl.bfloat16)
    r32_value = tl.dot(r32_left, r32_right)
    r32_value = r32_value.to(tl.bfloat16)
    tl.store($(vmm_1_ptr) + ((r32_row[:, None] * $(64)) + r32_col[None, :]), r32_value)
  }

theorem widthOriginal32_exact : widthOriginal32 1024 64=original32 := rfl

def startOriginal32 (rows cols : Nat) := (widthOriginal32 rows cols).surfaceBody.take 3

def bodyOriginal32 (rows cols : Nat) := (widthOriginal32 rows cols).surfaceBody.drop 3

theorem splitOriginal32 (rows cols : Nat) :
    (widthOriginal32 rows cols).surfaceBody = startOriginal32 rows cols ++ bodyOriginal32 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal32 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r32_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r32_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [320] "r32_lane"=some (fun i=>i.1.val)

def prepareOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal32 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal32,widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal32 rows cols (prepareOriginal32 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal32,State.setReg]

theorem safePrepareOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal32 rows cols) s := by
  simp [startOriginal32,widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal32 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal32 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal32,widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal32 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal32 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤64)
    (source0 : 327680≤b "vto_copy_3") (source1 : 20480≤b "input0") (out : 65536≤b "vmm_1") :
    Safety.traceSafeList (model rest) b (bodyOriginal32 rows cols) s := by
  simp [bodyOriginal32,widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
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

attribute [local irreducible] prepareOriginal32 workOriginal32 in
theorem phaseOriginal32At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤64) (source0 : 327680≤b "vto_copy_3") (source1 : 20480≤b "input0") (out : 65536≤b "vmm_1") :
    ∃ t, Trace (model rest) b (widthOriginal32 rows cols).surfaceBody s t := by
  let init := prepareOriginal32 rest rows cols s
  let axes := preparedOriginal32 rest rows cols s
  let work := workOriginal32 rest rows cols init.val axes
  have first : Trace (model rest) b (startOriginal32 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal32 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyOriginal32 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal32 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal32]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal32 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 327680≤b "vto_copy_3") (source1 : 20480≤b "input0") (out : 65536≤b "vmm_1") :
    ∃ t, Trace (model rest) b original32.surfaceBody s t := by
  simpa only [widthOriginal32_exact] using phaseOriginal32At rest 1024 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal32
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
