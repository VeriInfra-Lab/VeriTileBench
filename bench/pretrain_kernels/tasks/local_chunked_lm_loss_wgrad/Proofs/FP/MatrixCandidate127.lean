import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateSource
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

def widthCandidate127 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_13_ptr : RegionName := "candidate_vmm_13"
  triton {
    r127_row = tl.arange($(rows))
    r127_col = tl.arange($(cols))
    r127_lane = tl.arange($(64))
    r127_left = tl.load($(input0_ptr) + ((((((r127_row[:, None] * $(64)) + r127_lane[None, :] + $(18432)) / $(64)) % $(320)) * $(64)) + (((r127_row[:, None] * $(64)) + r127_lane[None, :] + $(18432)) % $(64))), dtype=tl.bfloat16)
    r127_right = tl.load($(candidate_vmul_ptr) + (((r127_col[None, :] % $(1024)) * $(64)) + (r127_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r127_value = tl.dot(r127_left, r127_right)
    r127_value = r127_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_13_ptr) + ((r127_row[:, None] * $(1024)) + r127_col[None, :]), r127_value)
  }

theorem widthCandidate127_exact : widthCandidate127 32 1024=candidate127 := rfl

def startCandidate127 (rows cols : Nat) := (widthCandidate127 rows cols).surfaceBody.take 3

def bodyCandidate127 (rows cols : Nat) := (widthCandidate127 rows cols).surfaceBody.drop 3

theorem splitCandidate127 (rows cols : Nat) :
    (widthCandidate127 rows cols).surfaceBody = startCandidate127 rows cols ++ bodyCandidate127 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate127 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r127_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r127_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r127_lane"=some (fun i=>i.1.val)

def prepareCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate127 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate127,widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate127 rows cols (prepareCandidate127 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate127,State.setReg]

theorem safePrepareCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate127 rows cols) s := by
  simp [startCandidate127,widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate127 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate127 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate127,widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate127 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate127 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤32) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_13") :
    Safety.traceSafeList (model rest) b (bodyCandidate127 rows cols) s := by
  simp [bodyCandidate127,widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate127 workCandidate127 in
theorem phaseCandidate127At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤32) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_13") :
    ∃ t, Trace (model rest) b (widthCandidate127 rows cols).surfaceBody s t := by
  let init := prepareCandidate127 rest rows cols s
  let axes := preparedCandidate127 rest rows cols s
  let work := workCandidate127 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate127 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate127 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate127 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate127 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate127]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate127 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 32768≤b "candidate_vmm_13") :
    ∃ t, Trace (model rest) b candidate127.surfaceBody s t := by
  simpa only [widthCandidate127_exact] using phaseCandidate127At rest 32 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate127
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
