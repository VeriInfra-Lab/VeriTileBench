import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource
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

def widthCandidate25 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r25_row = tl.arange($(rows))
    r25_col = tl.arange($(cols))
    r25_lane = tl.arange($(256))
    r25_left = tl.load($(candidate_vto_copy_17_ptr) + ((((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r25_row[:, None] * $(256)) + r25_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r25_row[:, None] * $(256)) + r25_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r25_right = tl.load($(candidate_vto_copy_2_ptr) + (((r25_col[None, :] % $(2048)) * $(256)) + (r25_lane[:, None] % $(256))), dtype=tl.bfloat16)
    r25_value = tl.dot(r25_left, r25_right)
    r25_value = r25_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_1_ptr) + ((r25_row[:, None] * $(2048)) + r25_col[None, :]), r25_value)
  }

theorem widthCandidate25_exact : widthCandidate25 256 2048=candidate25 := rfl

def startCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.take 3

def bodyCandidate25 (rows cols : Nat) := (widthCandidate25 rows cols).surfaceBody.drop 3

theorem splitCandidate25 (rows cols : Nat) :
    (widthCandidate25 rows cols).surfaceBody = startCandidate25 rows cols ++ bodyCandidate25 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate25 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r25_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r25_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r25_lane"=some (fun i=>i.1.val)

def prepareCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate25 rows cols (prepareCandidate25 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate25,State.setReg]

theorem safePrepareCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate25 rows cols) s := by
  simp [startCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate25 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate25 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate25 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate25 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤2048)
    (source0 : 65536≤b "candidate_vto_copy_17") (source1 : 524288≤b "candidate_vto_copy_2") (out : 524288≤b "candidate_vmm_1") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate25 rows cols) s := by
  simp [bodyCandidate25,widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate25 workCandidate25 in
theorem phaseCandidate25At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤2048) (source0 : 65536≤b "candidate_vto_copy_17") (source1 : 524288≤b "candidate_vto_copy_2") (out : 524288≤b "candidate_vmm_1") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate25 rows cols).surfaceBody s t := by
  let init := prepareCandidate25 rest rows cols s
  let axes := preparedCandidate25 rest rows cols s
  let work := workCandidate25 rest rows cols init.val axes
  have first : Trace (projectionModel rest) b (startCandidate25 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate25 rest rows cols s b⟩
  have last : Trace (projectionModel rest) b (bodyCandidate25 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate25 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate25]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate25 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "candidate_vto_copy_17") (source1 : 524288≤b "candidate_vto_copy_2") (out : 524288≤b "candidate_vmm_1") :
    ∃ t, Trace (projectionModel rest) b candidate25.surfaceBody s t := by
  simpa only [widthCandidate25_exact] using phaseCandidate25At rest 256 2048 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate25
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
