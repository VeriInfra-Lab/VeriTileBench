import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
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

def widthCandidate50 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r63_row = tl.arange($(rows))
    r63_col = tl.arange($(cols))
    r63_lane = tl.arange($(256))
    for r63_group in range($(1)) {
      r63_left = tl.load($(candidate_vto_copy_21_ptr) + ((((((r63_row[:, None] * $(256)) + r63_lane[None, :]) / $(256)) % $(128)) * $(256)) + (((r63_row[:, None] * $(256)) + r63_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r63_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r63_lane[:, None] * $(2048)) + r63_col[None, :]) / $(256)) % $(8)) * $(114688)) + ((((r63_lane[:, None] * $(2048)) + r63_col[None, :]) % $(256)) * $(256)) + ((((r63_lane[:, None] * $(2048)) + r63_col[None, :]) / $(2048)) % $(256)) + $(49152)), dtype=tl.bfloat16)
      r63_value = tl.dot(r63_left, r63_right)
      r63_value = r63_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_1_ptr) + ((r63_group * $(262144)) + (r63_row[:, None] * $(2048)) + r63_col[None, :]), r63_value)
    }
  }

theorem widthCandidate50_exact : (widthCandidate50 128 2048).surfaceBody = (Kernels.candidate.surfaceBody.drop 324).take 4 := rfl

def startCandidate50 (rows cols : Nat) := (widthCandidate50 rows cols).surfaceBody.take 3

def bodyCandidate50 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate50 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate50 (rows cols : Nat) :
    (widthCandidate50 rows cols).surfaceBody = startCandidate50 rows cols ++
      [.forRangeDyn "r63_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate50 rows cols)] := rfl

structure AxesCandidate50 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r63_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r63_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r63_lane"=some (fun i=>i.1.val)

def prepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate50 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate50 rows cols (prepareCandidate50 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate50,State.setReg]

theorem safePrepareCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate50 rows cols) s := by
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s) :
    {t : State Word // run (model rest) (bodyCandidate50 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤2048) (groupFit : group<1)
    (source0 : 32768≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_1") :
    Safety.traceSafeList (model rest) b (bodyCandidate50 rows cols) (s.setReg "r63_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate50 rows cols s) :
    AxesCandidate50 rows cols (workCandidate50 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate50,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate50 workCandidate50 in
theorem phaseCandidate50At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤2048) (source0 : 32768≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b (widthCandidate50 rows cols).surfaceBody s t := by
  let init := prepareCandidate50 rest rows cols s
  have first : Trace (model rest) b (startCandidate50 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate50 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<1) (axes : AxesCandidate50 rows cols a) :
      ∃ t, Trace (model rest) b (bodyCandidate50 rows cols) (a.setReg "r63_group" .nat [] (fun _=>group)) t ∧ AxesCandidate50 rows cols t := by
    let work := workCandidate50 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate50 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate50 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (model rest) b "r63_group" 1 (bodyCandidate50 rows cols) (AxesCandidate50 rows cols) each init.val (preparedCandidate50 rest rows cols s)
  rw [splitCandidate50]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate50 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 32768≤b "candidate_vto_copy_21") (source1 : 917504≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 324).take 4) s t := by
  simpa only [widthCandidate50_exact] using phaseCandidate50At rest 128 2048 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate50
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
