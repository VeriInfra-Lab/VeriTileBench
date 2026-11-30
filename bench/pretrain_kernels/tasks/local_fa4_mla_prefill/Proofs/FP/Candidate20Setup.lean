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

def widthCandidate20 (rows cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r20_row = tl.arange($(rows))
    r20_col = tl.arange($(cols))
    r20_lane = tl.arange($(lanes))
    for r20_group in range($(8)) {
      r20_left = tl.load($(candidate_vto_copy_7_ptr) + (((((((r20_group % $(8)) * $(65536)) + (r20_row[:, None] * $(512)) + r20_lane[None, :]) / $(65536)) % $(8)) * $(65536)) + ((((((r20_group % $(8)) * $(65536)) + (r20_row[:, None] * $(512)) + r20_lane[None, :]) / $(512)) % $(128)) * $(512)) + ((((r20_group % $(8)) * $(65536)) + (r20_row[:, None] * $(512)) + r20_lane[None, :]) % $(512))), dtype=tl.float32)
      r20_right = tl.load($(candidate_vto_copy_8_ptr) + ((((((r20_group % $(8)) * $(65536)) + (r20_lane[:, None] * $(128)) + r20_col[None, :]) % $(128)) * $(512)) + (((((r20_group % $(8)) * $(65536)) + (r20_lane[:, None] * $(128)) + r20_col[None, :]) / $(128)) % $(512))), dtype=tl.float32)
      r20_value = tl.dot(r20_left, r20_right)
      r20_value = r20_value.to(tl.float32)
      tl.store($(candidate_vbmm_3_ptr) + ((r20_group * $(16384)) + (r20_row[:, None] * $(128)) + r20_col[None, :]), r20_value)
    }
  }

theorem widthCandidate20_exact : widthCandidate20 128 128 512=candidate20 := rfl

def startCandidate20 (rows cols lanes : Nat) := (widthCandidate20 rows cols lanes).surfaceBody.take 3

def bodyCandidate20 (rows cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate20 rows cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate20 (rows cols lanes : Nat) :
    (widthCandidate20 rows cols lanes).surfaceBody = startCandidate20 rows cols lanes ++
      [.forRangeDyn "r20_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate20 rows cols lanes)] := rfl

structure AxesCandidate20 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r20_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r20_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r20_lane"=some (fun i=>i.1.val)

def prepareCandidate20 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate20 rows cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate20 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    AxesCandidate20 rows cols lanes (prepareCandidate20 rest rows cols lanes s).val := by
  constructor <;> simp [prepareCandidate20,State.setReg]

theorem safePrepareCandidate20 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate20 rows cols lanes) s := by
  simp [startCandidate20,widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate20 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate20 rows cols lanes).take 1

def rightCandidate20 (rows cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate20 rows cols lanes).drop 1).take 1

def dotCandidate20 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate20 rows cols lanes).drop 2

theorem partsCandidate20 (rows cols lanes : Nat) :
    bodyCandidate20 rows cols lanes =
      leftCandidate20 rows cols lanes ++ (rightCandidate20 rows cols lanes ++ dotCandidate20 rows cols lanes) := rfl

def GroupCandidate20 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r20_group"=some (fun _=>g)

#axiomsClean widthCandidate20_exact
#axiomsClean partsCandidate20
#axiomsClean preparedCandidate20
#axiomsClean safePrepareCandidate20

end
end VeriTile.Triton.FP.FA4MLA.Prefill
