import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.FA4MLA.Decode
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

def widthCandidate29 (rows cols : Nat) : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r29_row = tl.arange($(rows))
    r29_col = tl.arange($(cols))
    r29_lane = tl.arange($(256))
    r29_left = tl.load($(candidate_vto_copy_9_ptr) + ((((((r29_row[:, None] * $(256)) + r29_lane[None, :]) / $(256)) % $(8)) * $(256)) + (((r29_row[:, None] * $(256)) + r29_lane[None, :]) % $(256))), dtype=tl.bfloat16)
    r29_right = tl.load($(input3_ptr) + ((((((r29_lane[:, None] * $(512)) + r29_col[None, :]) / $(512)) % $(256)) * $(512)) + (((r29_lane[:, None] * $(512)) + r29_col[None, :]) % $(512)) + $(131072)), dtype=tl.bfloat16)
    r29_value = tl.dot(r29_left, r29_right)
    r29_value = r29_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_1_ptr) + ((r29_row[:, None] * $(512)) + r29_col[None, :]), r29_value)
  }

theorem widthCandidate29_exact : widthCandidate29 8 512=candidate29 := rfl

def startCandidate29 (rows cols : Nat) := (widthCandidate29 rows cols).surfaceBody.take 3

def bodyCandidate29 (rows cols : Nat) := (widthCandidate29 rows cols).surfaceBody.drop 3

theorem splitCandidate29 (rows cols : Nat) :
    (widthCandidate29 rows cols).surfaceBody = startCandidate29 rows cols ++ bodyCandidate29 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate29 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r29_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r29_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r29_lane"=some (fun i=>i.1.val)

def prepareCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate29 rows cols (prepareCandidate29 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate29,State.setReg]

theorem safePrepareCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate29 rows cols) s := by
  simp [startCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate29 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate29 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate29 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate29 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤8) (colsFit : cols≤512)
    (source0 : 2048≤b "candidate_vto_copy_9") (source1 : 524288≤b "input3") (out : 4096≤b "candidate_vmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate29 rows cols) s := by
  simp [bodyCandidate29,widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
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

attribute [local irreducible] prepareCandidate29 workCandidate29 in
theorem phaseCandidate29At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤8) (colsFit : cols≤512) (source0 : 2048≤b "candidate_vto_copy_9") (source1 : 524288≤b "input3") (out : 4096≤b "candidate_vmm_1") :
    ∃ t, Trace (model rest) b (widthCandidate29 rows cols).surfaceBody s t := by
  let init := prepareCandidate29 rest rows cols s
  let axes := preparedCandidate29 rest rows cols s
  let work := workCandidate29 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate29 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate29 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate29 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate29 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate29]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate29 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 2048≤b "candidate_vto_copy_9") (source1 : 524288≤b "input3") (out : 4096≤b "candidate_vmm_1") :
    ∃ t, Trace (model rest) b candidate29.surfaceBody s t := by
  simpa only [widthCandidate29_exact] using phaseCandidate29At rest 8 512 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate29
end
end VeriTile.Triton.FP.FA4MLA.Decode
