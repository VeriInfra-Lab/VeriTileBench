import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.HeadOutput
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
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r90_row = tl.arange($(rows))
    r90_col = tl.arange($(cols))
    r90_lane = tl.arange($(512))
    for r90_group in range($(8)) {
      r90_left = tl.load($(candidate_vcat_4_ptr) + (((((((r90_group % $(8)) * $(131072)) + (r90_row[:, None] * $(512)) + r90_lane[None, :]) / $(512)) % $(256)) * $(4096)) + ((((((r90_group % $(8)) * $(131072)) + (r90_row[:, None] * $(512)) + r90_lane[None, :]) / $(131072)) % $(8)) * $(512)) + ((((r90_group % $(8)) * $(131072)) + (r90_row[:, None] * $(512)) + r90_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r90_right = tl.load($(candidate_vto_copy_5_ptr) + (((((((r90_group % $(8)) * $(131072)) + (r90_lane[:, None] * $(256)) + r90_col[None, :]) / $(131072)) % $(8)) * $(229376)) + (((((r90_group % $(8)) * $(131072)) + (r90_lane[:, None] * $(256)) + r90_col[None, :]) % $(256)) * $(512)) + (((((r90_group % $(8)) * $(131072)) + (r90_lane[:, None] * $(256)) + r90_col[None, :]) / $(256)) % $(512)) + $(98304)), dtype=tl.bfloat16)
      r90_value = tl.dot(r90_left, r90_right)
      r90_value = r90_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_3_ptr) + ((r90_group * $(65536)) + (r90_row[:, None] * $(256)) + r90_col[None, :]), r90_value)
    }
  }

theorem code_exact : (code 256 256).surfaceBody = ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Kernels.candidate.surfaceBody.drop 488).take 4) := rfl

def start (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def body (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem split (rows cols : Nat) :
    (code rows cols).surfaceBody = start rows cols ++
      [.forRangeDyn "r90_group" (.constNat 0) (.constNat 8) (.constNat 1) (body rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r90_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r90_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [512] "r90_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (body rows cols) (s.setReg "r90_group" .nat [] (fun _=>group))=some t} := by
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
    (b : RegionName→Nat) (rowsFit : rows≤256) (colsFit : cols≤256) (groupFit : group<8)
    (source0 : 1048576≤b "candidate_vcat_4") (source1 : 1835008≤b "candidate_vto_copy_5") (out : 524288≤b "candidate_vbmm_3") :
    Safety.traceSafeList (model rest) b (body rows cols) (s.setReg "r90_group" .nat [] (fun _=>group)) := by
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

#axiomsClean code_exact
#axiomsClean safeWork

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.HeadOutput
