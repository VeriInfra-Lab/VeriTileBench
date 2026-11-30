import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.FA4MLA.Decode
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

def widthCandidate50 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  triton {
    r50_row = tl.arange($(1))
    r50_col = tl.arange($(cols))
    r50_lane = tl.arange($(lanes))
    for r50_group in range($(8)) {
      r50_left = tl.load($(candidate_vto_copy_17_ptr) + (((((((r50_group % $(8)) * $(512)) + (r50_row[:, None] * $(512)) + r50_lane[None, :]) / $(512)) % $(8)) * $(512)) + ((((r50_group % $(8)) * $(512)) + (r50_row[:, None] * $(512)) + r50_lane[None, :]) % $(512))), dtype=tl.float32)
      r50_right = tl.load($(candidate_vto_copy_18_ptr) + ((((((r50_group % $(8)) * $(131072)) + (r50_lane[:, None] * $(256)) + r50_col[None, :]) % $(256)) * $(512)) + (((((r50_group % $(8)) * $(131072)) + (r50_lane[:, None] * $(256)) + r50_col[None, :]) / $(256)) % $(512))), dtype=tl.float32)
      r50_value = tl.dot(r50_left, r50_right)
      r50_value = r50_value.to(tl.float32)
      tl.store($(candidate_vbmm_7_ptr) + ((r50_group * $(256)) + (r50_row[:, None] * $(256)) + r50_col[None, :]), r50_value)
    }
  }

theorem widthCandidate50_exact : widthCandidate50 256 512=candidate50 := rfl

def startCandidate50 (cols lanes : Nat) := (widthCandidate50 cols lanes).surfaceBody.take 3

def bodyCandidate50 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate50 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate50 (cols lanes : Nat) :
    (widthCandidate50 cols lanes).surfaceBody = startCandidate50 cols lanes ++
      [.forRangeDyn "r50_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate50 cols lanes)] := rfl

structure AxesCandidate50 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r50_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r50_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r50_lane"=some (fun i=>i.1.val)

def prepareCandidate50 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate50 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate50 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate50 cols lanes (prepareCandidate50 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate50,State.setReg]

theorem safePrepareCandidate50 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate50 cols lanes) s := by
  simp [startCandidate50,widthCandidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate50 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate50 cols lanes).take 1

def rightCandidate50 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate50 cols lanes).drop 1).take 1

def dotCandidate50 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate50 cols lanes).drop 2

theorem partsCandidate50 (cols lanes : Nat) :
    bodyCandidate50 cols lanes =
      leftCandidate50 cols lanes ++ (rightCandidate50 cols lanes ++ dotCandidate50 cols lanes) := rfl

def GroupCandidate50 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r50_group"=some (fun _=>g)

#axiomsClean widthCandidate50_exact
#axiomsClean partsCandidate50
#axiomsClean preparedCandidate50
#axiomsClean safePrepareCandidate50

end
end VeriTile.Triton.FP.FA4MLA.Decode
