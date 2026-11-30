import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.NonAbsorbWideScore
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

def widthCandidate16 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r16_row = tl.arange($(rows))
    r16_col = tl.arange($(cols))
    r16_lane = tl.arange($(512))
    r16_left = tl.load($(input0_ptr) + ((((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r16_row[:, None] * $(512)) + r16_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r16_row[:, None] * $(512)) + r16_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r16_right = tl.load($(candidate_vto_copy_ptr) + (((r16_col[None, :] % $(256)) * $(512)) + (r16_lane[:, None] % $(512))), dtype=tl.bfloat16)
    r16_value = tl.dot(r16_left, r16_right)
    r16_value = r16_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_ptr) + ((r16_row[:, None] * $(256)) + r16_col[None, :]), r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 256 256=candidate16 := rfl

def startCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.take 3

def bodyCandidate16 (rows cols : Nat) := (widthCandidate16 rows cols).surfaceBody.drop 3

theorem splitCandidate16 (rows cols : Nat) :
    (widthCandidate16 rows cols).surfaceBody = startCandidate16 rows cols ++ bodyCandidate16 rows cols := by
  exact (List.take_append_drop 3 _).symm

structure AxesCandidate16 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r16_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r16_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r16_lane"=some (fun i=>i.1.val)

def prepareCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate16 rows cols (prepareCandidate16 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate16,State.setReg]

theorem safePrepareCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate16 rows cols) s := by
  simp [startCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate16 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate16 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate16 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesCandidate16 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "candidate_vto_copy") (out : 65536≤b "candidate_vmm") :
    Safety.traceSafeList (model rest) b (bodyCandidate16 rows cols) s := by
  simp [bodyCandidate16,widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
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

attribute [local irreducible] prepareCandidate16 workCandidate16 in
theorem phaseCandidate16At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤256) (source0 : 131072≤b "input0") (source1 : 131072≤b "candidate_vto_copy") (out : 65536≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b (widthCandidate16 rows cols).surfaceBody s t := by
  let init := prepareCandidate16 rest rows cols s
  let axes := preparedCandidate16 rest rows cols s
  let work := workCandidate16 rest rows cols init.val axes
  have first : Trace (model rest) b (startCandidate16 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate16 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate16 rows cols) init.val work.val :=
    ⟨work.property,safeWorkCandidate16 rest rows cols init.val axes b rowsFit colsFit source0 source1 out⟩
  rw [splitCandidate16]
  exact ⟨work.val,first.concat last⟩

theorem phaseCandidate16 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "input0") (source1 : 131072≤b "candidate_vto_copy") (out : 65536≤b "candidate_vmm") :
    ∃ t, Trace (model rest) b candidate16.surfaceBody s t := by
  simpa only [widthCandidate16_exact] using phaseCandidate16At rest 256 256 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate16
end
end VeriTile.Triton.FP.NonAbsorbWideScore
