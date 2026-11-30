import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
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

def widthCandidate49 (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  triton {
    r49_row = tl.arange($(rows))
    r49_col = tl.arange($(cols))
    r49_lane = tl.arange($(256))
    for r49_group in range($(1)) {
      r49_left = tl.load($(candidate_vto_copy_19_ptr) + ((((((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))) / $(32768)) % $(2)) * $(32768)) + ((((((r49_row[:, None] * $(256)) + r49_lane[None, :]) / $(256)) % $(256)) % $(128)) * $(256)) + (((r49_row[:, None] * $(256)) + r49_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r49_right = tl.load($(candidate_vto_copy_5_ptr) + ((((((r49_lane[:, None] * $(1536)) + r49_col[None, :]) / $(192)) % $(8)) * $(114688)) + ((((r49_lane[:, None] * $(1536)) + r49_col[None, :]) % $(192)) * $(256)) + ((((r49_lane[:, None] * $(1536)) + r49_col[None, :]) / $(1536)) % $(256))), dtype=tl.bfloat16)
      r49_value = tl.dot(r49_left, r49_right)
      r49_value = r49_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_ptr) + ((r49_group * $(393216)) + (r49_row[:, None] * $(1536)) + r49_col[None, :]), r49_value)
    }
  }

theorem widthCandidate49_exact : widthCandidate49 256 1536=candidate49 := rfl

def startCandidate49 (rows cols : Nat) := (widthCandidate49 rows cols).surfaceBody.take 3

def bodyCandidate49 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate49 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate49 (rows cols : Nat) :
    (widthCandidate49 rows cols).surfaceBody = startCandidate49 rows cols ++
      [.forRangeDyn "r49_group" (.constNat 0) (.constNat 1) (.constNat 1) (bodyCandidate49 rows cols)] := rfl

structure AxesCandidate49 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r49_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r49_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r49_lane"=some (fun i=>i.1.val)

def prepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate49 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate49 rows cols (prepareCandidate49 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate49,State.setReg]

theorem safePrepareCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate49 rows cols) s := by
  simp [startCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤1536) (groupFit : group<1)
    (source0 : 65536≤b "candidate_vto_copy_19") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate49 rows cols) (s.setReg "r49_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate49,widthCandidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate49 rows cols s) :
    AxesCandidate49 rows cols (workCandidate49 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate49,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate49 workCandidate49 in
theorem phaseCandidate49At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤1536) (source0 : 65536≤b "candidate_vto_copy_19") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate49 rows cols).surfaceBody s t := by
  let init := prepareCandidate49 rest rows cols s
  have first : Trace (projectionModel rest) b (startCandidate49 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate49 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<1) (axes : AxesCandidate49 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate49 rows cols) (a.setReg "r49_group" .nat [] (fun _=>group)) t ∧ AxesCandidate49 rows cols t := by
    let work := workCandidate49 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate49 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate49 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r49_group" 1 (bodyCandidate49 rows cols) (AxesCandidate49 rows cols) each init.val (preparedCandidate49 rest rows cols s)
  rw [splitCandidate49]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate49 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 65536≤b "candidate_vto_copy_19") (source1 : 917504≤b "candidate_vto_copy_5") (out : 393216≤b "candidate_vbmm") :
    ∃ t, Trace (projectionModel rest) b candidate49.surfaceBody s t := by
  simpa only [widthCandidate49_exact] using phaseCandidate49At rest 256 1536 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate49
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
