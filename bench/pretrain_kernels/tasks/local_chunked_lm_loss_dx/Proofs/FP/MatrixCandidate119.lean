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

def widthCandidate119 (rows cols : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  let candidate_vmm_11_ptr : RegionName := "candidate_vmm_11"
  triton {
    r119_row = tl.arange($(rows))
    r119_col = tl.arange($(cols))
    r119_lane = tl.arange($(1024))
    r119_left = tl.load($(candidate_vto_copy_15_ptr) + (((r119_row[:, None] % $(96)) * $(1024)) + (r119_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r119_right = tl.load($(candidate_vmul_ptr) + (((r119_lane[:, None] % $(1024)) * $(64)) + (r119_col[None, :] % $(64))), dtype=tl.bfloat16)
    r119_value = tl.dot(r119_left, r119_right)
    r119_value = r119_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_11_ptr) + ((r119_row[:, None] * $(64)) + r119_col[None, :]), r119_value)
  }

theorem widthCandidate119_exact : widthCandidate119 96 64=candidate119 := rfl

def startCandidate119 (rows cols : Nat) := (widthCandidate119 rows cols).surfaceBody.take 3

def bodyCandidate119 (rows cols : Nat) := (widthCandidate119 rows cols).surfaceBody.drop 3

theorem splitCandidate119 (rows cols : Nat) :
    (widthCandidate119 rows cols).surfaceBody = startCandidate119 rows cols ++ bodyCandidate119 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate119 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r119_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r119_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r119_lane"=some (fun i=>i.1.val)

def prepareCandidate119 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate119 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate119,widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate119 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate119 rows cols (prepareCandidate119 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate119,State.setReg]

theorem safePrepareCandidate119 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate119 rows cols) s := by
  simp [startCandidate119,widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate119 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate119 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate119 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate119,widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate119 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate119 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤96) (colsFit : cols≤64)
    (source0 : 98304≤b "candidate_vto_copy_15") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_11") :
    Safety.traceSafeList (model rest) b (bodyCandidate119 rows cols) s := by
  simp [bodyCandidate119,widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate119 workCandidate119 in
theorem phaseCandidate119At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤96) (colsFit : cols≤64) (source0 : 98304≤b "candidate_vto_copy_15") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_11") :
    ∃ t, Trace (model rest) b (widthCandidate119 rows cols).surfaceBody s t := by
  let init := prepareCandidate119 rest rows cols s
  let axes := preparedCandidate119 rest rows cols s
  let work := workCandidate119 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate119 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate119 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate119 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate119 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate119]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate119 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 98304≤b "candidate_vto_copy_15") (source1 : 65536≤b "candidate_vmul") (out : 6144≤b "candidate_vmm_11") :
    ∃ t, Trace (model rest) b candidate119.surfaceBody s t := by
  simpa only [widthCandidate119_exact] using phaseCandidate119At rest 96 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate119
end
end VeriTile.Triton.FP.ChunkedLM.DX
