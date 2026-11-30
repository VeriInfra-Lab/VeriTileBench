import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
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

def widthOriginal28 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r28_row = tl.arange($(rows))
    r28_col = tl.arange($(cols))
    r28_lane = tl.arange($(512))
    r28_left = tl.load($(input0_ptr) + ((((((r28_row[:, None] * $(512)) + r28_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r28_row[:, None] * $(512)) + r28_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r28_row[:, None] * $(512)) + r28_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r28_right = tl.load($(vto_copy_3_ptr) + (((r28_col[None, :] % $(576)) * $(512)) + (r28_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r28_value = tl.dot(r28_left, r28_right)
    r28_value = r28_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r28_row[:, None] * $(576)) + r28_col[None, :]), r28_value)
  }

theorem widthOriginal28_exact : (widthOriginal28 256 576).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 146).take 8) := rfl

def startOriginal28 (rows cols : Nat) := (widthOriginal28 rows cols).surfaceBody.take 3

def bodyOriginal28 (rows cols : Nat) := (widthOriginal28 rows cols).surfaceBody.drop 3

theorem splitOriginal28 (rows cols : Nat) :
    (widthOriginal28 rows cols).surfaceBody = startOriginal28 rows cols ++ bodyOriginal28 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal28 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r28_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r28_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r28_lane"=some (fun i=>i.1.val)

def prepareOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal28 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal28,widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal28 rows cols (prepareOriginal28 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal28,State.setReg]

theorem safePrepareOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal28 rows cols) s := by
  simp [startOriginal28,widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal28 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal28 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal28,widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal28 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤576)
    (source0 : 131072≤b "input0") (source1 : 294912≤b "vto_copy_3") (out : 147456≤b "vmm_2") :
    Safety.traceSafeList (model rest) b (bodyOriginal28 rows cols) s := by
  simp [bodyOriginal28,widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareOriginal28 workOriginal28 in
theorem phaseOriginal28At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤576) (source0 : 131072≤b "input0") (source1 : 294912≤b "vto_copy_3") (out : 147456≤b "vmm_2") :
    ∃ t, Trace (model rest) b (widthOriginal28 rows cols).surfaceBody s t := by
  let init := prepareOriginal28 rest rows cols s
  let axes := preparedOriginal28 rest rows cols s
  let work := workOriginal28 rest rows cols init.val axes
  have first : Trace (model rest) b (startOriginal28 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal28 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyOriginal28 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal28 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal28]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal28 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "input0") (source1 : 294912≤b "vto_copy_3") (out : 147456≤b "vmm_2") :
    ∃ t, Trace (model rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 146).take 8) s t := by
  simpa only [widthOriginal28_exact] using phaseOriginal28At rest 256 576 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal28
end
end VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
