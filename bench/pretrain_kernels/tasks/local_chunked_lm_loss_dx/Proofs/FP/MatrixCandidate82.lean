import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.ChunkedLM.DX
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

def widthCandidate82 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_10_ptr : RegionName := "candidate_vmm_10"
  triton {
    r82_row = tl.arange($(rows))
    r82_col = tl.arange($(cols))
    r82_lane = tl.arange($(64))
    r82_left = tl.load($(input0_ptr) + ((((((r82_row[:, None] * $(64)) + r82_lane[None, :] + $(12288)) / $(64)) % $(320)) * $(64)) + (((r82_row[:, None] * $(64)) + r82_lane[None, :] + $(12288)) % $(64))), dtype=tl.bfloat16)
    r82_right = tl.load($(candidate_vmul_ptr) + (((r82_col[None, :] % $(1024)) * $(64)) + (r82_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r82_value = tl.dot(r82_left, r82_right)
    r82_value = r82_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_10_ptr) + ((r82_row[:, None] * $(1024)) + r82_col[None, :]), r82_value)
  }

theorem widthCandidate82_exact : widthCandidate82 96 1024=candidate82 := rfl

def startCandidate82 (rows cols : Nat) := (widthCandidate82 rows cols).surfaceBody.take 3

def bodyCandidate82 (rows cols : Nat) := (widthCandidate82 rows cols).surfaceBody.drop 3

theorem splitCandidate82 (rows cols : Nat) :
    (widthCandidate82 rows cols).surfaceBody = startCandidate82 rows cols ++ bodyCandidate82 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate82 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r82_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r82_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r82_lane"=some (fun i=>i.1.val)

def prepareCandidate82 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate82 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate82,widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate82 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate82 rows cols (prepareCandidate82 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate82,State.setReg]

theorem safePrepareCandidate82 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate82 rows cols) s := by
  simp [startCandidate82,widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate82 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate82 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate82 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate82,widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate82 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate82 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_10") :
    Safety.traceSafeList (model rest) b (bodyCandidate82 rows cols) s := by
  simp [bodyCandidate82,widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate82 workCandidate82 in
theorem phaseCandidate82At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_10") :
    ∃ t, Trace (model rest) b (widthCandidate82 rows cols).surfaceBody s t := by
  let init := prepareCandidate82 rest rows cols s
  let axes := preparedCandidate82 rest rows cols s
  let work := workCandidate82 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate82 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate82 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate82 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate82 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate82]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate82 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_10") :
    ∃ t, Trace (model rest) b candidate82.surfaceBody s t := by
  simpa only [widthCandidate82_exact] using phaseCandidate82At rest 96 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate82
end
end VeriTile.Triton.FP.ChunkedLM.DX
