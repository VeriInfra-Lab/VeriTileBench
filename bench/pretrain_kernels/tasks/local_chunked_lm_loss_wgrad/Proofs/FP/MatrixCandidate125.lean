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

def widthCandidate125 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  let candidate_vmm_12_ptr : RegionName := "candidate_vmm_12"
  triton {
    r125_row = tl.arange($(rows))
    r125_col = tl.arange($(cols))
    r125_lane = tl.arange($(96))
    r125_left = tl.load($(candidate_vto_copy_16_ptr) + (((r125_lane[None, :] % $(96)) * $(1024)) + (r125_row[:, None] % $(1024))), dtype=tl.float32)
    r125_right = tl.load($(candidate_vto_copy_17_ptr) + (((r125_lane[:, None] % $(96)) * $(64)) + (r125_col[None, :] % $(64))), dtype=tl.float32)
    r125_value = tl.dot(r125_left, r125_right)
    r125_value = r125_value.to(tl.float32)
    tl.store($(candidate_vmm_12_ptr) + ((r125_row[:, None] * $(64)) + r125_col[None, :]), r125_value)
  }

theorem widthCandidate125_exact : widthCandidate125 1024 64=candidate125 := rfl

def startCandidate125 (rows cols : Nat) := (widthCandidate125 rows cols).surfaceBody.take 3

def bodyCandidate125 (rows cols : Nat) := (widthCandidate125 rows cols).surfaceBody.drop 3

theorem splitCandidate125 (rows cols : Nat) :
    (widthCandidate125 rows cols).surfaceBody = startCandidate125 rows cols ++ bodyCandidate125 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate125 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r125_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r125_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [96] "r125_lane"=some (fun i=>i.1.val)

def prepareCandidate125 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate125 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate125,widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate125 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate125 rows cols (prepareCandidate125 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate125,State.setReg]

theorem safePrepareCandidate125 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate125 rows cols) s := by
  simp [startCandidate125,widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate125 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate125 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate125 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate125,widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate125 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate125 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤64)
    (source0 : 98304≤b "candidate_vto_copy_16") (source1 : 6144≤b "candidate_vto_copy_17") (out : 65536≤b "candidate_vmm_12") :
    Safety.traceSafeList (model rest) b (bodyCandidate125 rows cols) s := by
  simp [bodyCandidate125,widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate125 workCandidate125 in
theorem phaseCandidate125At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤64) (source0 : 98304≤b "candidate_vto_copy_16") (source1 : 6144≤b "candidate_vto_copy_17") (out : 65536≤b "candidate_vmm_12") :
    ∃ t, Trace (model rest) b (widthCandidate125 rows cols).surfaceBody s t := by
  let init := prepareCandidate125 rest rows cols s
  let axes := preparedCandidate125 rest rows cols s
  let work := workCandidate125 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate125 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate125 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate125 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate125 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate125]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate125 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 98304≤b "candidate_vto_copy_16") (source1 : 6144≤b "candidate_vto_copy_17") (out : 65536≤b "candidate_vmm_12") :
    ∃ t, Trace (model rest) b candidate125.surfaceBody s t := by
  simpa only [widthCandidate125_exact] using phaseCandidate125At rest 1024 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate125
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
