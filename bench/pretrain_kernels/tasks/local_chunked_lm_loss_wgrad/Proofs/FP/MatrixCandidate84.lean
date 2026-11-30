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

def widthCandidate84 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_12_ptr : RegionName := "candidate_vto_copy_12"
  let candidate_vto_copy_13_ptr : RegionName := "candidate_vto_copy_13"
  let candidate_vmm_9_ptr : RegionName := "candidate_vmm_9"
  triton {
    r84_row = tl.arange($(rows))
    r84_col = tl.arange($(cols))
    r84_lane = tl.arange($(96))
    r84_left = tl.load($(candidate_vto_copy_12_ptr) + (((r84_lane[None, :] % $(96)) * $(1024)) + (r84_row[:, None] % $(1024))), dtype=tl.float32)
    r84_right = tl.load($(candidate_vto_copy_13_ptr) + (((r84_lane[:, None] % $(96)) * $(64)) + (r84_col[None, :] % $(64))), dtype=tl.float32)
    r84_value = tl.dot(r84_left, r84_right)
    r84_value = r84_value.to(tl.float32)
    tl.store($(candidate_vmm_9_ptr) + ((r84_row[:, None] * $(64)) + r84_col[None, :]), r84_value)
  }

theorem widthCandidate84_exact : widthCandidate84 1024 64=candidate84 := rfl

def startCandidate84 (rows cols : Nat) := (widthCandidate84 rows cols).surfaceBody.take 3

def bodyCandidate84 (rows cols : Nat) := (widthCandidate84 rows cols).surfaceBody.drop 3

theorem splitCandidate84 (rows cols : Nat) :
    (widthCandidate84 rows cols).surfaceBody = startCandidate84 rows cols ++ bodyCandidate84 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate84 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r84_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r84_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [96] "r84_lane"=some (fun i=>i.1.val)

def prepareCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate84 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate84 rows cols (prepareCandidate84 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate84,State.setReg]

theorem safePrepareCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate84 rows cols) s := by
  simp [startCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate84 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate84 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate84 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate84 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤64)
    (source0 : 98304≤b "candidate_vto_copy_12") (source1 : 6144≤b "candidate_vto_copy_13") (out : 65536≤b "candidate_vmm_9") :
    Safety.traceSafeList (model rest) b (bodyCandidate84 rows cols) s := by
  simp [bodyCandidate84,widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate84 workCandidate84 in
theorem phaseCandidate84At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤64) (source0 : 98304≤b "candidate_vto_copy_12") (source1 : 6144≤b "candidate_vto_copy_13") (out : 65536≤b "candidate_vmm_9") :
    ∃ t, Trace (model rest) b (widthCandidate84 rows cols).surfaceBody s t := by
  let init := prepareCandidate84 rest rows cols s
  let axes := preparedCandidate84 rest rows cols s
  let work := workCandidate84 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate84 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate84 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate84 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate84 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate84]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate84 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 98304≤b "candidate_vto_copy_12") (source1 : 6144≤b "candidate_vto_copy_13") (out : 65536≤b "candidate_vmm_9") :
    ∃ t, Trace (model rest) b candidate84.surfaceBody s t := by
  simpa only [widthCandidate84_exact] using phaseCandidate84At rest 1024 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate84
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
