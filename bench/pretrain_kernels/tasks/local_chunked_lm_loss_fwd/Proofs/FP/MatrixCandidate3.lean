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

def widthCandidate3 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r3_row = tl.arange($(rows))
    r3_col = tl.arange($(cols))
    r3_lane = tl.arange($(64))
    r3_left = tl.load($(input0_ptr) + ((((((r3_row[:, None] * $(64)) + r3_lane[None, :]) / $(64)) % $(320)) * $(64)) + (((r3_row[:, None] * $(64)) + r3_lane[None, :]) % $(64))), dtype=tl.bfloat16)
    r3_right = tl.load($(candidate_vmul_ptr) + (((r3_col[None, :] % $(1024)) * $(64)) + (r3_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_ptr) + ((r3_row[:, None] * $(1024)) + r3_col[None, :]), r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 96 1024=candidate3 := rfl

def startCandidate3 (rows cols : Nat) := (widthCandidate3 rows cols).surfaceBody.take 3

def bodyCandidate3 (rows cols : Nat) := (widthCandidate3 rows cols).surfaceBody.drop 3

theorem splitCandidate3 (rows cols : Nat) :
    (widthCandidate3 rows cols).surfaceBody = startCandidate3 rows cols ++ bodyCandidate3 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate3 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r3_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r3_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r3_lane"=some (fun i=>i.1.val)

def prepareCandidate3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate3 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate3,widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate3 rows cols (prepareCandidate3 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate3,State.setReg]

theorem safePrepareCandidate3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate3 rows cols) s := by
  simp [startCandidate3,widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate3 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate3 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate3,widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate3 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate3 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate3 rows cols) s := by
  simp [bodyCandidate3,widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate3 workCandidate3 in
theorem phaseCandidate3At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b (widthCandidate3 rows cols).surfaceBody s t := by
  let init := prepareCandidate3 rest rows cols s
  let axes := preparedCandidate3 rest rows cols s
  let work := workCandidate3 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate3 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate3 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate3 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate3 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate3]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate3 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b candidate3.surfaceBody s t := by
  simpa only [widthCandidate3_exact] using phaseCandidate3At rest 96 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate3
end
end VeriTile.Triton.FP.ChunkedLM
