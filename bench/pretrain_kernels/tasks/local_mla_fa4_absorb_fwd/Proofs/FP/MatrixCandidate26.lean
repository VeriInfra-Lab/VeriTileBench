import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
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

def widthCandidate26 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r26_row = tl.arange($(rows))
    r26_col = tl.arange($(cols))
    r26_lane = tl.arange($(512))
    r26_left = tl.load($(input0_ptr) + ((((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r26_row[:, None] * $(512)) + r26_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r26_row[:, None] * $(512)) + r26_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r26_right = tl.load($(candidate_vto_copy_3_ptr) + (((r26_col[None, :] % $(576)) * $(512)) + (r26_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r26_value = tl.dot(r26_left, r26_right)
    r26_value = r26_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r26_row[:, None] * $(576)) + r26_col[None, :]), r26_value)
  }

theorem widthCandidate26_exact : (widthCandidate26 256 576).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 137).take 8) := rfl

def startCandidate26 (rows cols : Nat) := (widthCandidate26 rows cols).surfaceBody.take 3

def bodyCandidate26 (rows cols : Nat) := (widthCandidate26 rows cols).surfaceBody.drop 3

theorem splitCandidate26 (rows cols : Nat) :
    (widthCandidate26 rows cols).surfaceBody = startCandidate26 rows cols ++ bodyCandidate26 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate26 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r26_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r26_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r26_lane"=some (fun i=>i.1.val)

def prepareCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate26 rows cols (prepareCandidate26 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate26,State.setReg]

theorem safePrepareCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate26 rows cols) s := by
  simp [startCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate26 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate26 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate26 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate26 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤576)
    (source0 : 131072≤b "input0") (source1 : 294912≤b "candidate_vto_copy_3") (out : 147456≤b "candidate_vmm_2") :
    Safety.traceSafeList (model rest) b (bodyCandidate26 rows cols) s := by
  simp [bodyCandidate26,widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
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

attribute [local irreducible] prepareCandidate26 workCandidate26 in
theorem phaseCandidate26At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤576) (source0 : 131072≤b "input0") (source1 : 294912≤b "candidate_vto_copy_3") (out : 147456≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b (widthCandidate26 rows cols).surfaceBody s t := by
  let init := prepareCandidate26 rest rows cols s
  let axes := preparedCandidate26 rest rows cols s
  let work := workCandidate26 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate26 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate26 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate26 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate26 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate26]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate26 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "input0") (source1 : 294912≤b "candidate_vto_copy_3") (out : 147456≤b "candidate_vmm_2") :
    ∃ t, Trace (model rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 137).take 8) s t := by
  simpa only [widthCandidate26_exact] using phaseCandidate26At rest 256 576 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate26
end
end VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
