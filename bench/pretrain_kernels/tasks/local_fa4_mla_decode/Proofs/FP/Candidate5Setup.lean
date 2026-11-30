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

def widthCandidate5 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r5_row = tl.arange($(1))
    r5_col = tl.arange($(cols))
    r5_lane = tl.arange($(lanes))
    for r5_group in range($(8)) {
      r5_left = tl.load($(candidate_vto_copy_2_ptr) + (((((((r5_group % $(8)) * $(512)) + (r5_row[:, None] * $(512)) + r5_lane[None, :]) / $(512)) % $(8)) * $(512)) + ((((r5_group % $(8)) * $(512)) + (r5_row[:, None] * $(512)) + r5_lane[None, :]) % $(512))), dtype=tl.float32)
      r5_right = tl.load($(candidate_vto_copy_3_ptr) + ((((((r5_group % $(8)) * $(131072)) + (r5_lane[:, None] * $(256)) + r5_col[None, :]) % $(256)) * $(512)) + (((((r5_group % $(8)) * $(131072)) + (r5_lane[:, None] * $(256)) + r5_col[None, :]) / $(256)) % $(512))), dtype=tl.float32)
      r5_value = tl.dot(r5_left, r5_right)
      r5_value = r5_value.to(tl.float32)
      tl.store($(candidate_vbmm_1_ptr) + ((r5_group * $(256)) + (r5_row[:, None] * $(256)) + r5_col[None, :]), r5_value)
    }
  }

theorem widthCandidate5_exact : widthCandidate5 256 512=candidate5 := rfl

def startCandidate5 (cols lanes : Nat) := (widthCandidate5 cols lanes).surfaceBody.take 3

def bodyCandidate5 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate5 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate5 (cols lanes : Nat) :
    (widthCandidate5 cols lanes).surfaceBody = startCandidate5 cols lanes ++
      [.forRangeDyn "r5_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate5 cols lanes)] := rfl

structure AxesCandidate5 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r5_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r5_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r5_lane"=some (fun i=>i.1.val)

def prepareCandidate5 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate5 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate5 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate5 cols lanes (prepareCandidate5 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate5,State.setReg]

theorem safePrepareCandidate5 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate5 cols lanes) s := by
  simp [startCandidate5,widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate5 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate5 cols lanes).take 1

def rightCandidate5 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate5 cols lanes).drop 1).take 1

def dotCandidate5 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate5 cols lanes).drop 2

theorem partsCandidate5 (cols lanes : Nat) :
    bodyCandidate5 cols lanes =
      leftCandidate5 cols lanes ++ (rightCandidate5 cols lanes ++ dotCandidate5 cols lanes) := rfl

def GroupCandidate5 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r5_group"=some (fun _=>g)

#axiomsClean widthCandidate5_exact
#axiomsClean partsCandidate5
#axiomsClean preparedCandidate5
#axiomsClean safePrepareCandidate5

end
end VeriTile.Triton.FP.FA4MLA.Decode
