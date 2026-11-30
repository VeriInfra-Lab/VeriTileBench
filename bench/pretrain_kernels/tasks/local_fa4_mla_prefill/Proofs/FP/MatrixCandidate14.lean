import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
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

def widthCandidate14 (rows cols : Nat) : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r14_row = tl.arange($(rows))
    r14_col = tl.arange($(cols))
    r14_lane = tl.arange($(128))
    r14_left = tl.load($(candidate_vto_copy_4_ptr) + ((((((r14_row[:, None] * $(128)) + r14_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r14_row[:, None] * $(128)) + r14_lane[None, :]) / $(128)) % $(128)) * $(128)) + (((r14_row[:, None] * $(128)) + r14_lane[None, :]) % $(128))), dtype=tl.bfloat16)
    r14_right = tl.load($(input3_ptr) + ((((((r14_lane[:, None] * $(512)) + r14_col[None, :]) / $(512)) % $(128)) * $(512)) + (((r14_lane[:, None] * $(512)) + r14_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r14_value = tl.dot(r14_left, r14_right)
    r14_value = r14_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_ptr) + ((r14_row[:, None] * $(512)) + r14_col[None, :]), r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 1024 512=candidate14 := rfl

def startCandidate14 (rows cols : Nat) := (widthCandidate14 rows cols).surfaceBody.take 3

def bodyCandidate14 (rows cols : Nat) := (widthCandidate14 rows cols).surfaceBody.drop 3

theorem splitCandidate14 (rows cols : Nat) :
    (widthCandidate14 rows cols).surfaceBody = startCandidate14 rows cols ++ bodyCandidate14 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate14 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r14_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r14_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r14_lane"=some (fun i=>i.1.val)

def prepareCandidate14 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate14 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate14,widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate14 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate14 rows cols (prepareCandidate14 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate14,State.setReg]

theorem safePrepareCandidate14 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate14 rows cols) s := by
  simp [startCandidate14,widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate14 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate14 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate14 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate14,widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate14 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate14 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤1024) (colsFit : cols≤512)
    (source0 : 131072≤b "candidate_vto_copy_4") (source1 : 131072≤b "input3") (out : 524288≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate14 rows cols) s := by
  simp [bodyCandidate14,widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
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

attribute [local irreducible] prepareCandidate14 workCandidate14 in
theorem phaseCandidate14At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤1024) (colsFit : cols≤512) (source0 : 131072≤b "candidate_vto_copy_4") (source1 : 131072≤b "input3") (out : 524288≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b (widthCandidate14 rows cols).surfaceBody s t := by
  let init := prepareCandidate14 rest rows cols s
  let axes := preparedCandidate14 rest rows cols s
  let work := workCandidate14 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate14 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate14 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate14 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate14 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate14]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate14 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "candidate_vto_copy_4") (source1 : 131072≤b "input3") (out : 524288≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b candidate14.surfaceBody s t := by
  simpa only [widthCandidate14_exact] using phaseCandidate14At rest 1024 512 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate14
end
end VeriTile.Triton.FP.FA4MLA.Prefill
