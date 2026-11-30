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

def widthCandidate43 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  triton {
    r43_row = tl.arange($(rows))
    r43_col = tl.arange($(cols))
    r43_lane = tl.arange($(96))
    r43_left = tl.load($(candidate_vto_copy_8_ptr) + (((r43_lane[None, :] % $(96)) * $(1024)) + (r43_row[:, None] % $(1024))), dtype=tl.float32)
    r43_right = tl.load($(candidate_vto_copy_9_ptr) + (((r43_lane[:, None] % $(96)) * $(64)) + (r43_col[None, :] % $(64))), dtype=tl.float32)
    r43_value = tl.dot(r43_left, r43_right)
    r43_value = r43_value.to(tl.float32)
    tl.store($(candidate_vmm_6_ptr) + ((r43_row[:, None] * $(64)) + r43_col[None, :]), r43_value)
  }

theorem widthCandidate43_exact : widthCandidate43 1024 64=candidate43 := rfl

def startCandidate43 (rows cols : Nat) := (widthCandidate43 rows cols).surfaceBody.take 3

def bodyCandidate43 (rows cols : Nat) := (widthCandidate43 rows cols).surfaceBody.drop 3

theorem splitCandidate43 (rows cols : Nat) :
    (widthCandidate43 rows cols).surfaceBody = startCandidate43 rows cols ++ bodyCandidate43 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate43 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r43_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r43_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [96] "r43_lane"=some (fun i=>i.1.val)

def prepareCandidate43 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate43 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate43,widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate43 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate43 rows cols (prepareCandidate43 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate43,State.setReg]

theorem safePrepareCandidate43 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate43 rows cols) s := by
  simp [startCandidate43,widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate43 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate43 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate43 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate43,widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate43 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate43 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤64)
    (source0 : 98304≤b "candidate_vto_copy_8") (source1 : 6144≤b "candidate_vto_copy_9") (out : 65536≤b "candidate_vmm_6") :
    Safety.traceSafeList (model rest) b (bodyCandidate43 rows cols) s := by
  simp [bodyCandidate43,widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

attribute [local irreducible] prepareCandidate43 workCandidate43 in
theorem phaseCandidate43At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤64) (source0 : 98304≤b "candidate_vto_copy_8") (source1 : 6144≤b "candidate_vto_copy_9") (out : 65536≤b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b (widthCandidate43 rows cols).surfaceBody s t := by
  let init := prepareCandidate43 rest rows cols s
  let axes := preparedCandidate43 rest rows cols s
  let work := workCandidate43 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate43 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate43 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate43 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate43 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate43]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate43 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 98304≤b "candidate_vto_copy_8") (source1 : 6144≤b "candidate_vto_copy_9") (out : 65536≤b "candidate_vmm_6") :
    ∃ t, Trace (model rest) b candidate43.surfaceBody s t := by
  simpa only [widthCandidate43_exact] using phaseCandidate43At rest 1024 64 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate43
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
