import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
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

def widthOriginal61 (n0 : Nat) (n1 : Nat) (rows cols : Nat) : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vmm_4_ptr : RegionName := "vmm_4"
  triton {
    r64_row = tl.arange($(rows))
    r64_col = tl.arange($(cols))
    r64_lane = tl.arange($(2048))
    r64_left = tl.load($(vbmm_1_ptr) + ((((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r64_row[:, None] * $(2048)) + r64_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(n1)) + (((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((r64_row[:, None] * $(2048)) + r64_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r64_row[:, None] * $(2048)) + r64_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r64_right = tl.load($(vto_copy_6_ptr) + (((r64_col[None, :] % $(512)) * $(2048)) + (r64_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r64_value = tl.dot(r64_left, r64_right)
    r64_value = r64_value.to(tl.bfloat16)
    tl.store($(vmm_4_ptr) + ((r64_row[:, None] * $(512)) + r64_col[None, :]), r64_value)
  }

theorem widthOriginal61_exact : (widthOriginal61 262144 32768 256 512).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 337).take 8) := rfl

def startOriginal61 (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (widthOriginal61 n0 n1 rows cols).surfaceBody.take 3

def bodyOriginal61 (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (widthOriginal61 n0 n1 rows cols).surfaceBody.drop 3

theorem splitOriginal61 (n0 : Nat) (n1 : Nat) (rows cols : Nat) :
    (widthOriginal61 n0 n1 rows cols).surfaceBody = startOriginal61 n0 n1 rows cols ++ bodyOriginal61 n0 n1 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesOriginal61 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r64_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r64_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r64_lane"=some (fun i=>i.1.val)

def prepareOriginal61 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal61 n0 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal61,widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedOriginal61 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    AxesOriginal61 rows cols (prepareOriginal61 rest n0 n1 rows cols s).val := by
  constructor <;> simp [prepareOriginal61,State.setReg]

theorem safePrepareOriginal61 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal61 n0 n1 rows cols) s := by
  simp [startOriginal61,widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal61 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesOriginal61 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal61 n0 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal61,widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal61 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesOriginal61 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 524288≤b "vbmm_1") (source1 : 1048576≤b "vto_copy_6") (out : 131072≤b "vmm_4") (fixed_n0 : n0=262144) (fixed_n1 : n1=32768) :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal61 n0 n1 rows cols) s := by
  simp [bodyOriginal61,widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n1]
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

attribute [local irreducible] prepareOriginal61 workOriginal61 in
theorem phaseOriginal61At (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤512) (source0 : 524288≤b "vbmm_1") (source1 : 1048576≤b "vto_copy_6") (out : 131072≤b "vmm_4") (fixed_n0 : n0=262144) (fixed_n1 : n1=32768) :
    ∃ t, Trace (projectionModel rest) b (widthOriginal61 n0 n1 rows cols).surfaceBody s t := by
  let init := prepareOriginal61 rest n0 n1 rows cols s
  let axes := preparedOriginal61 rest n0 n1 rows cols s
  let work := workOriginal61 rest n0 n1 rows cols init.val axes
  have first : Trace (projectionModel rest) b (startOriginal61 n0 n1 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal61 rest n0 n1 rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyOriginal61 n0 n1 rows cols) init.val work.val :=
    ⟨work.property,safeWorkOriginal61 rest n0 n1 rows cols init.val axes b rowsFit colsFit source0 source1 out fixed_n0 fixed_n1⟩
  rw [splitOriginal61 n0 n1]
  exact ⟨work.val,first.concat last⟩

theorem phaseOriginal61 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 524288≤b "vbmm_1") (source1 : 1048576≤b "vto_copy_6") (out : 131072≤b "vmm_4") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 337).take 8) s t := by
  simpa only [widthOriginal61_exact] using phaseOriginal61At rest 262144 32768 256 512 s b (by decide) (by decide) source0 source1 out rfl rfl

#axiomsClean phaseOriginal61
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
