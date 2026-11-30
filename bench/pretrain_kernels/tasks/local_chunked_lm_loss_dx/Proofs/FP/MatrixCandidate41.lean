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

def widthCandidate41 (rows cols : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  triton {
    r41_row = tl.arange($(rows))
    r41_col = tl.arange($(cols))
    r41_lane = tl.arange($(1024))
    r41_left = tl.load($(candidate_vto_copy_7_ptr) + (((r41_row[:, None] % $(96)) * $(1024)) + (r41_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r41_right = tl.load($(candidate_vmul_ptr) + (((r41_lane[:, None] % $(1024)) * $(64)) + (r41_col[None, :] % $(64))), dtype=tl.bfloat16)
    r41_value = tl.dot(r41_left, r41_right)
    r41_value = r41_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_5_ptr) + ((r41_row[:, None] * $(64)) + r41_col[None, :]), r41_value)
  }

theorem widthCandidate41_exact : widthCandidate41 96 64=candidate41 := rfl

def startCandidate41 (rows cols : Nat) := (widthCandidate41 rows cols).surfaceBody.take 3

def bodyCandidate41 (rows cols : Nat) := (widthCandidate41 rows cols).surfaceBody.drop 3

theorem splitCandidate41 (rows cols : Nat) :
    (widthCandidate41 rows cols).surfaceBody = startCandidate41 rows cols ++ bodyCandidate41 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate41 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r41_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r41_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r41_lane"=some (fun i=>i.1.val)

def prepareCandidate41 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate41 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate41,widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate41 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate41 rows cols (prepareCandidate41 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate41,State.setReg]

theorem safePrepareCandidate41 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate41 rows cols) s := by
  simp [startCandidate41,widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate41 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate41 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate41 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate41,widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate41 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate41 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤64)
    (source0 : 98304≤b "candidate_vto_copy_7") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_5") :
    Safety.traceSafeList (model rest) b (bodyCandidate41 rows cols) s := by
  simp [bodyCandidate41,widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate41 workCandidate41 in
theorem phaseCandidate41At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤64) (source0 : 98304≤b "candidate_vto_copy_7") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_5") :
    ∃ t, Trace (model rest) b (widthCandidate41 rows cols).surfaceBody s t := by
  let init := prepareCandidate41 rest rows cols s
  let axes := preparedCandidate41 rest rows cols s
  let work := workCandidate41 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate41 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate41 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate41 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate41 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate41]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate41 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 98304≤b "candidate_vto_copy_7") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_5") :
    ∃ t, Trace (model rest) b candidate41.surfaceBody s t := by
  simpa only [widthCandidate41_exact] using phaseCandidate41At rest 96 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate41
end
end VeriTile.Triton.FP.ChunkedLM.DX
