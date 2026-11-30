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

def widthCandidate4 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r4_row = tl.arange($(rows))
    r4_col = tl.arange($(cols))
    r4_lane = tl.arange($(64))
    r4_left = tl.load($(input0_ptr) + ((((((r4_row[:, None] * $(64)) + r4_lane[None, :]) / $(64)) % $(320)) * $(64)) + (((r4_row[:, None] * $(64)) + r4_lane[None, :]) % $(64))), dtype=tl.bfloat16)
    r4_right = tl.load($(candidate_vmul_ptr) + (((r4_col[None, :] % $(1024)) * $(64)) + (r4_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r4_row[:, None] * $(1024)) + r4_col[None, :]), r4_value)
  }

theorem widthCandidate4_exact : widthCandidate4 96 1024=candidate4 := rfl

def startCandidate4 (rows cols : Nat) := (widthCandidate4 rows cols).surfaceBody.take 3

def bodyCandidate4 (rows cols : Nat) := (widthCandidate4 rows cols).surfaceBody.drop 3

theorem splitCandidate4 (rows cols : Nat) :
    (widthCandidate4 rows cols).surfaceBody = startCandidate4 rows cols ++ bodyCandidate4 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate4 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r4_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r4_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [64] "r4_lane"=some (fun i=>i.1.val)

def prepareCandidate4 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate4 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate4,widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate4 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate4 rows cols (prepareCandidate4 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate4,State.setReg]

theorem safePrepareCandidate4 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate4 rows cols) s := by
  simp [startCandidate4,widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate4 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate4 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate4 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate4,widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate4 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate4 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤1024)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_4") :
    Safety.traceSafeList (model rest) b (bodyCandidate4 rows cols) s := by
  simp [bodyCandidate4,widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate4 workCandidate4 in
theorem phaseCandidate4At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤1024) (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b (widthCandidate4 rows cols).surfaceBody s t := by
  let init := prepareCandidate4 rest rows cols s
  let axes := preparedCandidate4 rest rows cols s
  let work := workCandidate4 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate4 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate4 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate4 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate4 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate4]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate4 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 20480≤b "input0") (source1 : 65536≤b "candidate_vmul") (out : 98304≤b "candidate_vmm_4") :
    ∃ t, Trace (model rest) b candidate4.surfaceBody s t := by
  simpa only [widthCandidate4_exact] using phaseCandidate4At rest 96 1024 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate4
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
