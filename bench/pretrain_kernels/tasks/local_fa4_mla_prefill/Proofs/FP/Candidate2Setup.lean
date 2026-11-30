import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.FA4MLA.Prefill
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

def widthCandidate2 (rows cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(lanes))
    for r2_group in range($(8)) {
      r2_left = tl.load($(candidate_vto_copy_ptr) + (((((((r2_group % $(8)) * $(8192)) + (r2_row[:, None] * $(64)) + r2_lane[None, :]) / $(8192)) % $(8)) * $(8192)) + ((((((r2_group % $(8)) * $(8192)) + (r2_row[:, None] * $(64)) + r2_lane[None, :]) / $(64)) % $(128)) * $(64)) + ((((r2_group % $(8)) * $(8192)) + (r2_row[:, None] * $(64)) + r2_lane[None, :]) % $(64))), dtype=tl.float32)
      r2_right = tl.load($(candidate_vto_copy_1_ptr) + ((((((r2_group % $(8)) * $(8192)) + (r2_lane[:, None] * $(128)) + r2_col[None, :]) % $(128)) * $(64)) + (((((r2_group % $(8)) * $(8192)) + (r2_lane[:, None] * $(128)) + r2_col[None, :]) / $(128)) % $(64))), dtype=tl.float32)
      r2_value = tl.dot(r2_left, r2_right)
      r2_value = r2_value.to(tl.float32)
      tl.store($(candidate_vbmm_ptr) + ((r2_group * $(16384)) + (r2_row[:, None] * $(128)) + r2_col[None, :]), r2_value)
    }
  }

theorem widthCandidate2_exact : widthCandidate2 128 128 64=candidate2 := rfl

def startCandidate2 (rows cols lanes : Nat) := (widthCandidate2 rows cols lanes).surfaceBody.take 3

def bodyCandidate2 (rows cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate2 rows cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate2 (rows cols lanes : Nat) :
    (widthCandidate2 rows cols lanes).surfaceBody = startCandidate2 rows cols lanes ++
      [.forRangeDyn "r2_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate2 rows cols lanes)] := rfl

structure AxesCandidate2 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r2_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r2_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r2_lane"=some (fun i=>i.1.val)

def prepareCandidate2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate2 rows cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate2,widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    AxesCandidate2 rows cols lanes (prepareCandidate2 rest rows cols lanes s).val := by
  constructor <;> simp [prepareCandidate2,State.setReg]

theorem safePrepareCandidate2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate2 rows cols lanes) s := by
  simp [startCandidate2,widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate2 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate2 rows cols lanes).take 1

def rightCandidate2 (rows cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate2 rows cols lanes).drop 1).take 1

def dotCandidate2 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate2 rows cols lanes).drop 2

theorem partsCandidate2 (rows cols lanes : Nat) :
    bodyCandidate2 rows cols lanes =
      leftCandidate2 rows cols lanes ++ (rightCandidate2 rows cols lanes ++ dotCandidate2 rows cols lanes) := rfl

def GroupCandidate2 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r2_group"=some (fun _=>g)

#axiomsClean widthCandidate2_exact
#axiomsClean partsCandidate2
#axiomsClean preparedCandidate2
#axiomsClean safePrepareCandidate2

end
end VeriTile.Triton.FP.FA4MLA.Prefill
