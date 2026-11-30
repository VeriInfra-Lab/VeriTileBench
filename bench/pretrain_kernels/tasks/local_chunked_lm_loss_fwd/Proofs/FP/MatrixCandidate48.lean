import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.ChunkedLM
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

def widthCandidate48 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r48_row = tl.arange($(rows))
    r48_col = tl.arange($(cols))
    r48_lane = tl.arange($(64))
    r48_left = tl.load($(input0_ptr) + ((((((r48_row[:, None] * $(64)) + r48_lane[None, :] + $(18432)) / $(64)) % $(320)) * $(64)) + (((r48_row[:, None] * $(64)) + r48_lane[None, :] + $(18432)) % $(64))), dtype=tl.bfloat16)
    r48_right = tl.load($(candidate_vmul_ptr) + (((r48_col[None, :] % $(1024)) * $(64)) + (r48_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r48_value = tl.dot(r48_left, r48_right)
    r48_value = r48_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r48_row[:, None] * $(1024)) + r48_col[None, :]), r48_value)
  }

theorem widthCandidate48_exact : widthCandidate48 32 1024=candidate48 := rfl

def startCandidate48 (rows cols : Nat) := (widthCandidate48 rows cols).surfaceBody.take 3

def bodyCandidate48 (rows cols : Nat) := (widthCandidate48 rows cols).surfaceBody.drop 3

theorem splitCandidate48 (rows cols : Nat) :
    (widthCandidate48 rows cols).surfaceBody = startCandidate48 rows cols ++ bodyCandidate48 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate48 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r48_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r48_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r48_lane"=some (fun i=>i.1.val)

def prepareCandidate48 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate48 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate48,widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate48 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate48 rows cols (prepareCandidate48 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate48,State.setReg]

theorem safePrepareCandidate48 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate48 rows cols) s := by
  simp [startCandidate48,widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate48 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate48 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate48 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate48,widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate48 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate48 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤32) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_3") :
    Safety.traceSafeList (model rest) b (bodyCandidate48 rows cols) s := by
  simp [bodyCandidate48,widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate48 workCandidate48 in
theorem phaseCandidate48At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤32) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_3") :
    ∃ t, Trace (model rest) b (widthCandidate48 rows cols).surfaceBody s t := by
  let init := prepareCandidate48 rest rows cols s
  let axes := preparedCandidate48 rest rows cols s
  let work := workCandidate48 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate48 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate48 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate48 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate48 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate48]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate48 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_3") :
    ∃ t, Trace (model rest) b candidate48.surfaceBody s t := by
  simpa only [widthCandidate48_exact] using phaseCandidate48At rest 32 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate48
end
end VeriTile.Triton.FP.ChunkedLM
