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

def widthCandidate166 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vmm_15_ptr : RegionName := "candidate_vmm_15"
  triton {
    r166_row = tl.arange($(rows))
    r166_col = tl.arange($(cols))
    r166_lane = tl.arange($(32))
    r166_left = tl.load($(candidate_vto_copy_20_ptr) + (((r166_lane[None, :] % $(32)) * $(1024)) + (r166_row[:, None] % $(1024))), dtype=tl.float32)
    r166_right = tl.load($(candidate_vto_copy_21_ptr) + (((r166_lane[:, None] % $(32)) * $(64)) + (r166_col[None, :] % $(64))), dtype=tl.float32)
    r166_value = tl.dot(r166_left, r166_right)
    r166_value = r166_value.to(tl.float32)
    tl.store($(candidate_vmm_15_ptr) + ((r166_row[:, None] * $(64)) + r166_col[None, :]), r166_value)
  }

theorem widthCandidate166_exact : widthCandidate166 1024 64=candidate166 := rfl

def startCandidate166 (rows cols : Nat) := (widthCandidate166 rows cols).surfaceBody.take 3

def bodyCandidate166 (rows cols : Nat) := (widthCandidate166 rows cols).surfaceBody.drop 3

theorem splitCandidate166 (rows cols : Nat) :
    (widthCandidate166 rows cols).surfaceBody = startCandidate166 rows cols ++ bodyCandidate166 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate166 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r166_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r166_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [32] "r166_lane"=some (fun i=>i.1.val)

def prepareCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate166 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate166,widthCandidate166,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate166 rows cols (prepareCandidate166 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate166,State.setReg]

theorem safePrepareCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate166 rows cols) s := by
  simp [startCandidate166,widthCandidate166,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate166 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate166 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate166,widthCandidate166,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate166 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate166 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤64)
    (source0 : 32768≤b "candidate_vto_copy_20") (source1 : 2048≤b "candidate_vto_copy_21") (out : 65536≤b "candidate_vmm_15") :
    Safety.traceSafeList (model rest) b (bodyCandidate166 rows cols) s := by
  simp [bodyCandidate166,widthCandidate166,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate166 workCandidate166 in
theorem phaseCandidate166At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤64) (source0 : 32768≤b "candidate_vto_copy_20") (source1 : 2048≤b "candidate_vto_copy_21") (out : 65536≤b "candidate_vmm_15") :
    ∃ t, Trace (model rest) b (widthCandidate166 rows cols).surfaceBody s t := by
  let init := prepareCandidate166 rest rows cols s
  let axes := preparedCandidate166 rest rows cols s
  let work := workCandidate166 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate166 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate166 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate166 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate166 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate166]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate166 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 32768≤b "candidate_vto_copy_20") (source1 : 2048≤b "candidate_vto_copy_21") (out : 65536≤b "candidate_vmm_15") :
    ∃ t, Trace (model rest) b candidate166.surfaceBody s t := by
  simpa only [widthCandidate166_exact] using phaseCandidate166At rest 1024 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate166
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
