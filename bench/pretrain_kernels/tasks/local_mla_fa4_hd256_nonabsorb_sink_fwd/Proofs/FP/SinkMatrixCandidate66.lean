import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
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

def widthCandidate66 (n0 : Nat) (n1 : Nat) (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r70_row = tl.arange($(rows))
    r70_col = tl.arange($(cols))
    r70_lane = tl.arange($(256))
    for r70_group in range($(8)) {
      r70_left = tl.load($(candidate_vto_copy_23_ptr) + (((((((r70_group % $(8)) * $(n0)) + (r70_row[:, None] * $(256)) + r70_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r70_group % $(8)) * $(n0)) + (r70_row[:, None] * $(256)) + r70_lane[None, :]) / $(256)) % $(128)) * $(256)) + ((((r70_group % $(8)) * $(n0)) + (r70_row[:, None] * $(256)) + r70_lane[None, :]) % $(256))), dtype=tl.float32)
      r70_right = tl.load($(candidate_vto_copy_24_ptr) + (((((((r70_group % $(8)) * $(n0)) + (r70_lane[:, None] * $(128)) + r70_col[None, :]) / $(n0)) % $(8)) * $(n0)) + (((((r70_group % $(8)) * $(n0)) + (r70_lane[:, None] * $(128)) + r70_col[None, :]) % $(128)) * $(256)) + (((((r70_group % $(8)) * $(n0)) + (r70_lane[:, None] * $(128)) + r70_col[None, :]) / $(128)) % $(256))), dtype=tl.float32)
      r70_value = tl.dot(r70_left, r70_right)
      r70_value = r70_value.to(tl.float32)
      tl.store($(candidate_vbmm_4_ptr) + ((r70_group * $(n1)) + (r70_row[:, None] * $(128)) + r70_col[None, :]), r70_value)
    }
  }

theorem widthCandidate66_exact : (widthCandidate66 32768 16384 128 128).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 360).take 4 := rfl

def startCandidate66 (n0 : Nat) (n1 : Nat) (rows cols : Nat) := (widthCandidate66 n0 n1 rows cols).surfaceBody.take 3

def bodyCandidate66 (n0 : Nat) (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((widthCandidate66 n0 n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate66 (n0 : Nat) (n1 : Nat) (rows cols : Nat) :
    (widthCandidate66 n0 n1 rows cols).surfaceBody = startCandidate66 n0 n1 rows cols ++
      [.forRangeDyn "r70_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate66 n0 n1 rows cols)] := rfl

structure AxesCandidate66 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r70_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r70_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r70_lane"=some (fun i=>i.1.val)

def prepareCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startCandidate66 n0 n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    AxesCandidate66 rows cols (prepareCandidate66 rest n0 n1 rows cols s).val := by
  constructor <;> simp [prepareCandidate66,State.setReg]

theorem safePrepareCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startCandidate66 n0 n1 rows cols) s := by
  simp [startCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate66 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyCandidate66 n0 n1 rows cols) (s.setReg "r70_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate66 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 262144≤b "candidate_vto_copy_26") (source1 : 262144≤b "candidate_vto_copy_27") (out : 131072≤b "candidate_vbmm_4") (fixed_n0 : n0=32768) (fixed_n1 : n1=16384) :
    Safety.traceSafeList (projectionModel rest) b (bodyCandidate66 n0 n1 rows cols) (s.setReg "r70_group" .nat [] (fun _=>group)) := by
  simp [bodyCandidate66,widthCandidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n1]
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

theorem stableAxesCandidate66 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesCandidate66 rows cols s) :
    AxesCandidate66 rows cols (workCandidate66 rest n0 n1 rows cols s group axes).val := by
  constructor <;> simp [workCandidate66,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareCandidate66 workCandidate66 in
theorem phaseCandidate66At (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤128) (source0 : 262144≤b "candidate_vto_copy_26") (source1 : 262144≤b "candidate_vto_copy_27") (out : 131072≤b "candidate_vbmm_4") (fixed_n0 : n0=32768) (fixed_n1 : n1=16384) :
    ∃ t, Trace (projectionModel rest) b (widthCandidate66 n0 n1 rows cols).surfaceBody s t := by
  let init := prepareCandidate66 rest n0 n1 rows cols s
  have first : Trace (projectionModel rest) b (startCandidate66 n0 n1 rows cols) s init.val :=
    ⟨init.property,safePrepareCandidate66 rest n0 n1 rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<8) (axes : AxesCandidate66 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyCandidate66 n0 n1 rows cols) (a.setReg "r70_group" .nat [] (fun _=>group)) t ∧ AxesCandidate66 rows cols t := by
    let work := workCandidate66 rest n0 n1 rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkCandidate66 rest n0 n1 rows cols a group axes b rowsFit colsFit inside source0 source1 out fixed_n0 fixed_n1⟩,
      stableAxesCandidate66 rest n0 n1 rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r70_group" 8 (bodyCandidate66 n0 n1 rows cols) (AxesCandidate66 rows cols) each init.val (preparedCandidate66 rest n0 n1 rows cols s)
  rw [splitCandidate66 n0 n1]
  exact ⟨t,first.concat body⟩

theorem phaseCandidate66 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 262144≤b "candidate_vto_copy_26") (source1 : 262144≤b "candidate_vto_copy_27") (out : 131072≤b "candidate_vbmm_4") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 360).take 4) s t := by
  simpa only [widthCandidate66_exact] using phaseCandidate66At rest 32768 16384 128 128 s b (by decide) (by decide) source0 source1 out rfl rfl

#axiomsClean phaseCandidate66
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
