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

def widthCandidate45 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  triton {
    r45_row = tl.arange($(rows))
    r45_col = tl.arange($(cols))
    r45_lane = tl.arange($(64))
    r45_left = tl.load($(input0_ptr) + ((((((r45_row[:, None] * $(64)) + r45_lane[None, :] + $(6144)) / $(64)) % $(320)) * $(64)) + (((r45_row[:, None] * $(64)) + r45_lane[None, :] + $(6144)) % $(64))), dtype=tl.bfloat16)
    r45_right = tl.load($(candidate_vmul_ptr) + (((r45_col[None, :] % $(1024)) * $(64)) + (r45_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r45_value = tl.dot(r45_left, r45_right)
    r45_value = r45_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_7_ptr) + ((r45_row[:, None] * $(1024)) + r45_col[None, :]), r45_value)
  }

theorem widthCandidate45_exact : widthCandidate45 96 1024=candidate45 := rfl

def startCandidate45 (rows cols : Nat) := (widthCandidate45 rows cols).surfaceBody.take 3

def bodyCandidate45 (rows cols : Nat) := (widthCandidate45 rows cols).surfaceBody.drop 3

theorem splitCandidate45 (rows cols : Nat) :
    (widthCandidate45 rows cols).surfaceBody = startCandidate45 rows cols ++ bodyCandidate45 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate45 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r45_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r45_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r45_lane"=some (fun i=>i.1.val)

def prepareCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate45 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate45,widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate45 rows cols (prepareCandidate45 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate45,State.setReg]

theorem safePrepareCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate45 rows cols) s := by
  simp [startCandidate45,widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate45 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate45 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate45,widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate45 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate45 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_7") :
    Safety.traceSafeList (model rest) b (bodyCandidate45 rows cols) s := by
  simp [bodyCandidate45,widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate45 workCandidate45 in
theorem phaseCandidate45At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_7") :
    ∃ t, Trace (model rest) b (widthCandidate45 rows cols).surfaceBody s t := by
  let init := prepareCandidate45 rest rows cols s
  let axes := preparedCandidate45 rest rows cols s
  let work := workCandidate45 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate45 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate45 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate45 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate45 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate45]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate45 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_7") :
    ∃ t, Trace (model rest) b candidate45.surfaceBody s t := by
  simpa only [widthCandidate45_exact] using phaseCandidate45At rest 96 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate45
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
