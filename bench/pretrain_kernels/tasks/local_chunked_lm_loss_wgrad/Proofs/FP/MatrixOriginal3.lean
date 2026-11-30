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

def widthOriginal3 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r3_row = tl.arange($(rows))
    r3_col = tl.arange($(cols))
    r3_lane = tl.arange($(64))
    r3_left = tl.load($(input0_ptr) + (((r3_row[:, None] % $(320)) * $(64)) + (r3_lane[None, :] % $(64))), dtype=tl.bfloat16)
    r3_right = tl.load($(vmul_ptr) + (((r3_col[None, :] % $(1024)) * $(64)) + (r3_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r3_row[:, None] * $(1024)) + r3_col[None, :]), r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 320 1024=original3 := rfl

def startOriginal3 (rows cols : Nat) := (widthOriginal3 rows cols).surfaceBody.take 3

def bodyOriginal3 (rows cols : Nat) := (widthOriginal3 rows cols).surfaceBody.drop 3

theorem splitOriginal3 (rows cols : Nat) :
    (widthOriginal3 rows cols).surfaceBody = startOriginal3 rows cols ++ bodyOriginal3 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal3 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r3_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r3_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r3_lane"=some (fun i=>i.1.val)

def prepareOriginal3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal3 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal3,widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal3 rows cols (prepareOriginal3 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal3,State.setReg]

theorem safePrepareOriginal3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal3 rows cols) s := by
  simp [startOriginal3,widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal3 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal3 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal3,widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal3 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤320) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "vmul") (out : 327680≤b "vmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal3 rows cols) s := by
  simp [bodyOriginal3,widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareOriginal3 workOriginal3 in
theorem phaseOriginal3At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤320) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "vmul") (out : 327680≤b "vmm") :
    ∃ t, Trace (model rest) b (widthOriginal3 rows cols).surfaceBody s t := by
  let init := prepareOriginal3 rest rows cols s
  let axes := preparedOriginal3 rest rows cols s
  let work := workOriginal3 rest rows cols init.val axes
  have first : Trace (model rest) b (startOriginal3 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal3 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyOriginal3 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal3 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal3]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal3 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "vmul") (out : 327680≤b "vmm") :
    ∃ t, Trace (model rest) b original3.surfaceBody s t := by
  simpa only [widthOriginal3_exact] using phaseOriginal3At rest 320 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal3
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
