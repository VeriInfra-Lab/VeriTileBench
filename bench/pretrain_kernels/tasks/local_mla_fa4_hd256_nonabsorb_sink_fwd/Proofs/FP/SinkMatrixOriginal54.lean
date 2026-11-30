import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalSource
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

def widthOriginal54 (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) : ComputeKernel :=
  let vcat_2_ptr : RegionName := "vcat_2"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r56_row = tl.arange($(rows))
    r56_col = tl.arange($(cols))
    r56_lane = tl.arange($(256))
    for r56_group in range($(16)) {
      r56_left = tl.load($(vcat_2_ptr) + (((((((r56_group % $(16)) * $(n0)) + (r56_row[:, None] * $(256)) + r56_lane[None, :]) / $(n1)) % $(2)) * $(n1)) + ((((((r56_group % $(16)) * $(n0)) + (r56_row[:, None] * $(256)) + r56_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r56_group % $(16)) * $(n0)) + (r56_row[:, None] * $(256)) + r56_lane[None, :]) / $(256)) % $(128)) * $(256)) + ((((r56_group % $(16)) * $(n0)) + (r56_row[:, None] * $(256)) + r56_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r56_right = tl.load($(vcat_3_ptr) + (((((((r56_group % $(16)) * $(n0)) + (r56_lane[:, None] * $(128)) + r56_col[None, :]) / $(n1)) % $(2)) * $(n1)) + ((((((r56_group % $(16)) * $(n0)) + (r56_lane[:, None] * $(128)) + r56_col[None, :]) / $(n0)) % $(8)) * $(n0)) + (((((r56_group % $(16)) * $(n0)) + (r56_lane[:, None] * $(128)) + r56_col[None, :]) % $(128)) * $(256)) + (((((r56_group % $(16)) * $(n0)) + (r56_lane[:, None] * $(128)) + r56_col[None, :]) / $(128)) % $(256))), dtype=tl.bfloat16)
      r56_value = tl.dot(r56_left, r56_right)
      r56_value = r56_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r56_group * $(n2)) + (r56_row[:, None] * $(128)) + r56_col[None, :]), r56_value)
    }
  }

theorem widthOriginal54_exact : (widthOriginal54 32768 262144 16384 128 128).surfaceBody =
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 293).take 4 := rfl

def startOriginal54 (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) := (widthOriginal54 n0 n1 n2 rows cols).surfaceBody.take 3

def bodyOriginal54 (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((widthOriginal54 n0 n1 n2 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal54 (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) :
    (widthOriginal54 n0 n1 n2 rows cols).surfaceBody = startOriginal54 n0 n1 n2 rows cols ++
      [.forRangeDyn "r56_group" (.constNat 0) (.constNat 16) (.constNat 1) (bodyOriginal54 n0 n1 n2 rows cols)] := rfl

structure AxesOriginal54 (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r56_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r56_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r56_lane"=some (fun i=>i.1.val)

def prepareOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (startOriginal54 n0 n1 n2 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal54,widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem preparedOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) :
    AxesOriginal54 rows cols (prepareOriginal54 rest n0 n1 n2 rows cols s).val := by
  constructor <;> simp [prepareOriginal54,State.setReg]

theorem safePrepareOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (projectionModel rest) b (startOriginal54 n0 n1 n2 rows cols) s := by
  simp [startOriginal54,widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def workOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal54 rows cols s) :
    {t : State Word // run (projectionModel rest) (bodyOriginal54 n0 n1 n2 rows cols) (s.setReg "r56_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [bodyOriginal54,widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWorkOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal54 rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<16)
    (source0 : 524288≤b "vcat_2") (source1 : 524288≤b "vcat_3") (out : 262144≤b "vbmm") (fixed_n0 : n0=32768) (fixed_n1 : n1=262144) (fixed_n2 : n2=16384) :
    Safety.traceSafeList (projectionModel rest) b (bodyOriginal54 n0 n1 n2 rows cols) (s.setReg "r56_group" .nat [] (fun _=>group)) := by
  simp [bodyOriginal54,widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n1,fixed_n2]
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

theorem stableAxesOriginal54 (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : AxesOriginal54 rows cols s) :
    AxesOriginal54 rows cols (workOriginal54 rest n0 n1 n2 rows cols s group axes).val := by
  constructor <;> simp [workOriginal54,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepareOriginal54 workOriginal54 in
theorem phaseOriginal54At (rest : Algebra Word) (n0 : Nat) (n1 : Nat) (n2 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤128) (colsFit : cols≤128) (source0 : 524288≤b "vcat_2") (source1 : 524288≤b "vcat_3") (out : 262144≤b "vbmm") (fixed_n0 : n0=32768) (fixed_n1 : n1=262144) (fixed_n2 : n2=16384) :
    ∃ t, Trace (projectionModel rest) b (widthOriginal54 n0 n1 n2 rows cols).surfaceBody s t := by
  let init := prepareOriginal54 rest n0 n1 n2 rows cols s
  have first : Trace (projectionModel rest) b (startOriginal54 n0 n1 n2 rows cols) s init.val :=
    ⟨init.property,safePrepareOriginal54 rest n0 n1 n2 rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<16) (axes : AxesOriginal54 rows cols a) :
      ∃ t, Trace (projectionModel rest) b (bodyOriginal54 n0 n1 n2 rows cols) (a.setReg "r56_group" .nat [] (fun _=>group)) t ∧ AxesOriginal54 rows cols t := by
    let work := workOriginal54 rest n0 n1 n2 rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWorkOriginal54 rest n0 n1 n2 rows cols a group axes b rowsFit colsFit inside source0 source1 out fixed_n0 fixed_n1 fixed_n2⟩,
      stableAxesOriginal54 rest n0 n1 n2 rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (projectionModel rest) b "r56_group" 16 (bodyOriginal54 n0 n1 n2 rows cols) (AxesOriginal54 rows cols) each init.val (preparedOriginal54 rest n0 n1 n2 rows cols s)
  rw [splitOriginal54 n0 n1 n2]
  exact ⟨t,first.concat body⟩

theorem phaseOriginal54 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 524288≤b "vcat_2") (source1 : 524288≤b "vcat_3") (out : 262144≤b "vbmm") :
    ∃ t, Trace (projectionModel rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 293).take 4) s t := by
  simpa only [widthOriginal54_exact] using phaseOriginal54At rest 32768 262144 16384 128 128 s b (by decide) (by decide) source0 source1 out rfl rfl rfl

#axiomsClean phaseOriginal54
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
