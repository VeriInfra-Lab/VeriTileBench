import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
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

def widthCandidate74 (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  triton {
    r80_row = tl.arange($(rows))
    r80_col = tl.arange($(cols))
    r80_lane = tl.arange($(128))
    for r80_group in range($(8)) {
      r80_left = tl.load($(candidate_vto_copy_29_ptr) + (((((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r80_group % $(8)) * $(16384)) + (r80_row[:, None] * $(128)) + r80_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r80_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) % $(256)) + $(262144)), dtype=tl.bfloat16)
      r80_value = tl.dot(r80_left, r80_right)
      r80_value = r80_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_5_ptr) + ((r80_group * $(32768)) + (r80_row[:, None] * $(256)) + r80_col[None, :]), r80_value)
    }
  }

theorem widthCandidate74_exact : (widthCandidate74 128 256).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 412).take 4) := rfl

def startCandidate74 (rows cols : Nat) := (widthCandidate74 rows cols).surfaceBody.take 3

def bodyCandidate74 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate74 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate74 (rows cols : Nat) :
    (widthCandidate74 rows cols).surfaceBody = startCandidate74 rows cols ++
      [.forRangeDyn "r80_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate74 rows cols)] := rfl

structure AxesCandidate74 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r80_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r80_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r80_lane"=some (fun i=>i.1.val)

def prepareCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate74 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate74 rows cols (prepareCandidate74 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate74,State.setReg]

theorem safePrepareCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate74 rows cols) s := by
  simp [startCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate74 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate74 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate74 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_5") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate74 rows cols) (s.setReg "r80_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate74,widthCandidate74,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate74 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate74 rows cols s) :
    AxesCandidate74 rows cols (workCandidate74 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate74,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate74 workCandidate74 in
theorem phaseCandidate74At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤256) (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_5") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate74 rows cols).surfaceBody s t := by
  let init := prepareCandidate74 rest rows cols s
  have first : Trace (projectionModel rest) b (startCandidate74 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate74 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<8) (axes : AxesCandidate74 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate74 rows cols) (a.setReg "r80_group" .nat [] (fun _=>group)) t ∧ AxesCandidate74 rows cols t := by
    let work := workCandidate74 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate74 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate74 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r80_group" 8 (bodyCandidate74 rows cols) (AxesCandidate74 rows cols) each init.val (preparedCandidate74 rest rows cols s)
  rw [splitCandidate74]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate74 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "candidate_vto_copy_29") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_5") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 412).take 4) s t := by
  simpa only [widthCandidate74_exact] using phaseCandidate74At rest 128 256 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate74
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
