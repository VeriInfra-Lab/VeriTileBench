import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.HeadOutput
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

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r81_row = tl.arange($(rows))
    r81_col = tl.arange($(cols))
    r81_lane = tl.arange($(512))
    for r81_group in range($(8)) {
      r81_left = tl.load($(candidate_vcat_2_ptr) + (((((((r81_group % $(8)) * $(131072)) + (r81_row[:, None] * $(512)) + r81_lane[None, :]) / $(512)) % $(256)) * $(4096)) + ((((((r81_group % $(8)) * $(131072)) + (r81_row[:, None] * $(512)) + r81_lane[None, :]) / $(131072)) % $(8)) * $(512)) + ((((r81_group % $(8)) * $(131072)) + (r81_row[:, None] * $(512)) + r81_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r81_right = tl.load($(candidate_vto_copy_5_ptr) + (((((((r81_group % $(8)) * $(65536)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) / $(65536)) % $(8)) * $(131072)) + (((((r81_group % $(8)) * $(65536)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) % $(128)) * $(512)) + (((((r81_group % $(8)) * $(65536)) + (r81_lane[:, None] * $(128)) + r81_col[None, :]) / $(128)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r81_value = tl.dot(r81_left, r81_right)
      r81_value = r81_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r81_group * $(32768)) + (r81_row[:, None] * $(128)) + r81_col[None, :]), r81_value)
    }
  }

theorem code_exact : (code 256 128).surfaceBody = ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 431).take 4) := rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++
      [.forRangeDyn "r81_group" (.constNat 0) (.constNat 8) (.constNat 1) (body rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r81_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r81_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r81_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (start rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem safePrepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (start rows cols) s := by
  simp [start,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def work (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (body rows cols) (s.setReg "r81_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,arithmetic,VeriTile.Triton.FP.FA4MLA.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,axes.row,axes.col,axes.reduction]
  try rfl

theorem safeWork (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 1048576≤b "candidate_vcat_2") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_3") :
    Safety.traceSafeList (model rest) b (body rows cols) (s.setReg "r81_group" .nat [] (fun _=>group)) := by
  simp [body,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem stableAxes (rest : Algebra Word) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (work rest rows cols s group axes).val := by
  constructor <;> simp [work,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

attribute [local irreducible] prepare work in
theorem phaseAt (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat)
    (rowsFit : rows≤256) (colsFit : cols≤128) (source0 : 1048576≤b "candidate_vcat_2") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b (code rows cols).surfaceBody s t := by
  let init := prepare rest rows cols s
  have first : Trace (model rest) b (start rows cols) s init.val :=
    ⟨init.property,safePrepare rest rows cols s b⟩
  have each (group : Nat) (a : State Word) (inside : group<8) (axes : Axes rows cols a) :
      ∃ t, Trace (model rest) b (body rows cols) (a.setReg "r81_group" .nat [] (fun _=>group)) t ∧ Axes rows cols t := by
    let work := work rest rows cols a group axes
    exact ⟨work.val,
      ⟨work.property,safeWork rest rows cols a group axes b rowsFit colsFit inside source0 source1 out⟩,
      stableAxes rest rows cols a group axes⟩
  obtain ⟨t,body,_⟩ := VeriTile.Triton.FP.FA4Shape.verifiedWritingLoop
    (model rest) b "r81_group" 8 (body rows cols) (Axes rows cols) each init.val (prepared rest rows cols s)
  rw [split]
  exact ⟨t,first.concat body⟩

theorem phase (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (source0 : 1048576≤b "candidate_vcat_2") (source1 : 1048576≤b "candidate_vto_copy_5") (out : 262144≤b "candidate_vbmm_3") :
    ∃ t, Trace (model rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 431).take 4) s t := by
  simpa only [code_exact] using phaseAt rest 256 128 s b (by decide) (by decide) source0 source1 out

/-- The value projection reads the upper half of each head's key-weight tile. -/
theorem value_head_off_first_lane (group column lane : Nat) (fitsColumn : column < 128)
    (fitsLane : lane < 512) :
    (group * 131072 + column * 512 + lane + 65536) / 512 % 256 ≠ 0 := by
  have divide : (group * 131072 + column * 512 + lane + 65536) / 512 =
      group * 256 + column + 128 := by omega
  rw [divide]
  omega

#axiomsClean value_head_off_first_lane
#axiomsClean phase
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.HeadOutput
