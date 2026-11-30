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

def widthCandidate76 (n0 : Nat) (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r82_row = tl.arange($(rows))
    r82_col = tl.arange($(cols))
    r82_lane = tl.arange($(2048))
    r82_left = tl.load($(candidate_vcat_6_ptr) + ((((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((((((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r82_row[:, None] * $(2048)) + r82_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(256)) + (((((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(n0)) % $(2)) * $(n0)) + (((((r82_row[:, None] * $(2048)) + r82_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r82_row[:, None] * $(2048)) + r82_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r82_right = tl.load($(candidate_vto_copy_6_ptr) + (((r82_col[None, :] % $(512)) * $(2048)) + (r82_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r82_value = tl.dot(r82_left, r82_right)
    r82_value = r82_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r82_row[:, None] * $(512)) + r82_col[None, :]), r82_value)
  }

theorem widthCandidate76_exact : (widthCandidate76 262144 256 512).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 421).take 8) := rfl

def startCandidate76 (n0 : Nat) (rows cols : Nat) := (widthCandidate76 n0 rows cols).surfaceBody.take 3

def bodyCandidate76 (n0 : Nat) (rows cols : Nat) := (widthCandidate76 n0 rows cols).surfaceBody.drop 3

theorem splitCandidate76 (n0 : Nat) (rows cols : Nat) :
    (widthCandidate76 n0 rows cols).surfaceBody = startCandidate76 n0 rows cols ++ bodyCandidate76 n0 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate76 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r82_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r82_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [2048] "r82_lane"=some (fun i=>i.1.val)

def prepareCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate76 n0 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) :
    AxesCandidate76 rows cols (prepareCandidate76 rest n0 rows cols s).val := by
  constructor <;> simp [prepareCandidate76,State.setReg]

theorem safePrepareCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate76 n0 rows cols) s := by
  simp [startCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate76 n0 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate76 (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) (axes : AxesCandidate76 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤512)
    (source0 : 524288≤b "candidate_vcat_6") (source1 : 1048576≤b "candidate_vto_copy_6") (out : 131072≤b "candidate_vmm_3") (fixed_n0 : n0=262144) :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate76 n0 rows cols) s := by
  simp [bodyCandidate76,widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0]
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

attribute [local irreducible] prepareCandidate76 workCandidate76 in
theorem phaseCandidate76At (rest : Algebra Word) (n0 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤512) (source0 : 524288≤b "candidate_vcat_6") (source1 : 1048576≤b "candidate_vto_copy_6") (out : 131072≤b "candidate_vmm_3") (fixed_n0 : n0=262144) :
    ∃ t, Trace (projectionModel rest) b (widthCandidate76 n0 rows cols).surfaceBody s t := by
  let init := prepareCandidate76 rest n0 rows cols s
  let axes := preparedCandidate76 rest n0 rows cols s
  let work := workCandidate76 rest n0 rows cols init.val axes
  have first : Trace (projectionModel rest) b (startCandidate76 n0 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate76 rest n0 rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyCandidate76 n0 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate76 rest n0 rows cols init.val axes b rowsFit colsFit source0 source1 out fixed_n0⟩
  rw [splitCandidate76 n0]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate76 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 524288≤b "candidate_vcat_6") (source1 : 1048576≤b "candidate_vto_copy_6") (out : 131072≤b "candidate_vmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 421).take 8) s t := by
  simpa only [widthCandidate76_exact] using phaseCandidate76At rest 262144 256 512 s b (by decide) (by decide) source0 source1 out rfl

#axiomsClean phaseCandidate76
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
