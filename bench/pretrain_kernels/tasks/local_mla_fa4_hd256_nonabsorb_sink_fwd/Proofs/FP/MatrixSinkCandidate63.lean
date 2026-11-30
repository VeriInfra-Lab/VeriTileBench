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

def widthCandidate63 (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r67_row = tl.arange($(rows))
    r67_col = tl.arange($(cols))
    r67_lane = tl.arange($(128))
    for r67_group in range($(8)) {
      r67_left = tl.load($(candidate_vto_copy_25_ptr) + (((((((r67_group % $(8)) * $(16384)) + (r67_row[:, None] * $(128)) + r67_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r67_group % $(8)) * $(16384)) + (r67_row[:, None] * $(128)) + r67_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r67_group % $(8)) * $(16384)) + (r67_row[:, None] * $(128)) + r67_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r67_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r67_group % $(8)) * $(32768)) + (r67_lane[:, None] * $(256)) + r67_col[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r67_group % $(8)) * $(32768)) + (r67_lane[:, None] * $(256)) + r67_col[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r67_group % $(8)) * $(32768)) + (r67_lane[:, None] * $(256)) + r67_col[None, :]) % $(256))), dtype=tl.bfloat16)
      r67_value = tl.dot(r67_left, r67_right)
      r67_value = r67_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r67_group * $(32768)) + (r67_row[:, None] * $(256)) + r67_col[None, :]), r67_value)
    }
  }

theorem widthCandidate63_exact : (widthCandidate63 128 256).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 346).take 4) := rfl

def startCandidate63 (rows cols : Nat) := (widthCandidate63 rows cols).surfaceBody.take 3

def bodyCandidate63 (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate63 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate63 (rows cols : Nat) :
    (widthCandidate63 rows cols).surfaceBody = startCandidate63 rows cols ++
      [.forRangeDyn "r67_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate63 rows cols)] := rfl

structure AxesCandidate63 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r67_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r67_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [128] "r67_lane"=some (fun i=>i.1.val)

def prepareCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate63 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    AxesCandidate63 rows cols (prepareCandidate63 rest rows cols s).val := by
  constructor <;> simp [prepareCandidate63,State.setReg]

theorem safePrepareCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate63 rows cols) s := by
  simp [startCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate63 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate63 rows cols) (s.setReg "r67_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate63 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤256) (groupFit : group<8)
    (source0 : 131072≤b "candidate_vto_copy_25") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_3") :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate63 rows cols) (s.setReg "r67_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate63,widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxesCandidate63 (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate63 rows cols s) :
    AxesCandidate63 rows cols (workCandidate63 rest rows cols s group axes).val := by
  constructor <;> simp [workCandidate63,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate63 workCandidate63 in
theorem phaseCandidate63At (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤256) (source0 : 131072≤b "candidate_vto_copy_25") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_3") :
    ∃ t, Trace (projectionModel rest) b (widthCandidate63 rows cols).surfaceBody s t := by
  let init := prepareCandidate63 rest rows cols s
  have first : Trace (projectionModel rest) b (startCandidate63 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate63 rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<8) (axes : AxesCandidate63 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate63 rows cols) (a.setReg "r67_group" .nat [] (fun _=>group)) t ∧ AxesCandidate63 rows cols t := by
    let work := workCandidate63 rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate63 rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxesCandidate63 rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r67_group" 8 (bodyCandidate63 rows cols) (AxesCandidate63 rows cols) each init.val (preparedCandidate63 rest rows cols s)
  rw [splitCandidate63]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate63 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 131072≤b "candidate_vto_copy_25") (source1 : 524288≤b "candidate_vbmm_1") (out : 262144≤b "candidate_vbmm_3") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 346).take 4) s t := by
  simpa only [widthCandidate63_exact] using phaseCandidate63At rest 128 256 s b (by decide) (by decide) source0 source1 out

#axiomsClean phaseCandidate63
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
