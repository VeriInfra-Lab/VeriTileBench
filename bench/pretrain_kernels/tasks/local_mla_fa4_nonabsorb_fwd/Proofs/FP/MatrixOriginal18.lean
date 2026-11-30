import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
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

def widthOriginal18 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r18_row = tl.arange($(rows))
    r18_col = tl.arange($(cols))
    r18_lane = tl.arange($(512))
    r18_left = tl.load($(input0_ptr) + ((((((r18_row[:, None] * $(512)) + r18_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r18_row[:, None] * $(512)) + r18_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r18_row[:, None] * $(512)) + r18_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r18_right = tl.load($(vto_copy_ptr) + (((r18_col[None, :] % $(256)) * $(512)) + (r18_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r18_value = tl.dot(r18_left, r18_right)
    r18_value = r18_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r18_row[:, None] * $(256)) + r18_col[None, :]), r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 256 256=original18 := rfl

def startOriginal18 (rows cols : Nat) := (widthOriginal18 rows cols).surfaceBody.take 3

def bodyOriginal18 (rows cols : Nat) := (widthOriginal18 rows cols).surfaceBody.drop 3

theorem splitOriginal18 (rows cols : Nat) :
    (widthOriginal18 rows cols).surfaceBody = startOriginal18 rows cols ++ bodyOriginal18 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal18 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r18_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r18_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r18_lane"=some (fun i=>i.1.val)

def prepareOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal18 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesOriginal18 rows cols (prepareOriginal18 rest rows cols s).val := by
  constructor <;> simp [prepareOriginal18,State.setReg]

theorem safePrepareOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal18 rows cols) s := by
  simp [startOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal18 rows cols s) :
    {t : State Word // run (model rest) (bodyOriginal18 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal18 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm") :
    Safety.traceSafeList (model rest) b (bodyOriginal18 rows cols) s := by
  simp [bodyOriginal18,widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareOriginal18 workOriginal18 in
theorem phaseOriginal18At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤256) (source0 : 131072≤b "input0") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm") :
    ∃ t, Trace (model rest) b (widthOriginal18 rows cols).surfaceBody s t := by
  let init := prepareOriginal18 rest rows cols s
  let axes := preparedOriginal18 rest rows cols s
  let work := workOriginal18 rest rows cols init.val axes
  have first : Trace (model rest) b (startOriginal18 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal18 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyOriginal18 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal18 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitOriginal18]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal18 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "vto_copy") (out : 65536≤b "vmm") :
    ∃ t, Trace (model rest) b original18.surfaceBody s t := by
  simpa only [widthOriginal18_exact] using phaseOriginal18At rest 256 256 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseOriginal18
end
end VeriTile.Triton.FP.NonAbsorbWideScore
