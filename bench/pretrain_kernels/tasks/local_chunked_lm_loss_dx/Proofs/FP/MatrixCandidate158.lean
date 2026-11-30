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

def widthCandidate158 (rows cols : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vmm_14_ptr : RegionName := "candidate_vmm_14"
  triton {
    r158_row = tl.arange($(rows))
    r158_col = tl.arange($(cols))
    r158_lane = tl.arange($(1024))
    r158_left = tl.load($(candidate_vto_copy_19_ptr) + (((r158_row[:, None] % $(32)) * $(1024)) + (r158_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r158_right = tl.load($(candidate_vmul_ptr) + (((r158_lane[:, None] % $(1024)) * $(64)) + (r158_col[None, :] % $(64))), dtype=tl.bfloat16)
    r158_value = tl.dot(r158_left, r158_right)
    r158_value = r158_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_14_ptr) + ((r158_row[:, None] * $(64)) + r158_col[None, :]), r158_value)
  }

theorem widthCandidate158_exact : widthCandidate158 32 64=candidate158 := rfl

def startCandidate158 (rows cols : Nat) := (widthCandidate158 rows cols).surfaceBody.take 3

def bodyCandidate158 (rows cols : Nat) := (widthCandidate158 rows cols).surfaceBody.drop 3

theorem splitCandidate158 (rows cols : Nat) :
    (widthCandidate158 rows cols).surfaceBody = startCandidate158 rows cols ++ bodyCandidate158 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate158 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r158_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r158_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [1024] "r158_lane"=some (fun i=>i.1.val)

def prepareCandidate158 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate158 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate158,widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate158 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate158 rows cols (prepareCandidate158 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate158,State.setReg]

theorem safePrepareCandidate158 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate158 rows cols) s := by
  simp [startCandidate158,widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate158 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate158 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate158 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate158,widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate158 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate158 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤32) (colsFit : cols≤64)
    (source0 : 32768≤b "candidate_vto_copy_19") (source1 : 65536≤b "candidate_vmul") (out : 2048≤b "candidate_vmm_14") :
    Safety.traceSafeList (model rest) b (bodyCandidate158 rows cols) s := by
  simp [bodyCandidate158,widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate158 workCandidate158 in
theorem phaseCandidate158At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤32) (colsFit : cols≤64) (source0 : 32768≤b "candidate_vto_copy_19") (source1 : 65536≤b "candidate_vmul") (out : 2048≤b "candidate_vmm_14") :
    ∃ t, Trace (model rest) b (widthCandidate158 rows cols).surfaceBody s t := by
  let init := prepareCandidate158 rest rows cols s
  let axes := preparedCandidate158 rest rows cols s
  let work := workCandidate158 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate158 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate158 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate158 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate158 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate158]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate158 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 32768≤b "candidate_vto_copy_19") (source1 : 65536≤b "candidate_vmul") (out : 2048≤b "candidate_vmm_14") :
    ∃ t, Trace (model rest) b candidate158.surfaceBody s t := by
  simpa only [widthCandidate158_exact] using phaseCandidate158At rest 32 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate158
end
end VeriTile.Triton.FP.ChunkedLM.DX
