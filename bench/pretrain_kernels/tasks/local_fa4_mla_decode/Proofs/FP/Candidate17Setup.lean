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

def widthCandidate17 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r17_row = tl.arange($(1))
    r17_col = tl.arange($(cols))
    r17_lane = tl.arange($(lanes))
    for r17_group in range($(8)) {
      r17_left = tl.load($(candidate_vto_copy_5_ptr) + (((((((r17_group % $(8)) * $(64)) + (r17_row[:, None] * $(64)) + r17_lane[None, :]) / $(64)) % $(8)) * $(64)) + ((((r17_group % $(8)) * $(64)) + (r17_row[:, None] * $(64)) + r17_lane[None, :]) % $(64))), dtype=tl.float32)
      r17_right = tl.load($(candidate_vto_copy_6_ptr) + ((((((r17_group % $(8)) * $(16384)) + (r17_lane[:, None] * $(256)) + r17_col[None, :]) % $(256)) * $(64)) + (((((r17_group % $(8)) * $(16384)) + (r17_lane[:, None] * $(256)) + r17_col[None, :]) / $(256)) % $(64))), dtype=tl.float32)
      r17_value = tl.dot(r17_left, r17_right)
      r17_value = r17_value.to(tl.float32)
      tl.store($(candidate_vbmm_2_ptr) + ((r17_group * $(256)) + (r17_row[:, None] * $(256)) + r17_col[None, :]), r17_value)
    }
  }

theorem widthCandidate17_exact : widthCandidate17 256 64=candidate17 := rfl

def startCandidate17 (cols lanes : Nat) := (widthCandidate17 cols lanes).surfaceBody.take 3

def bodyCandidate17 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate17 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate17 (cols lanes : Nat) :
    (widthCandidate17 cols lanes).surfaceBody = startCandidate17 cols lanes ++
      [.forRangeDyn "r17_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate17 cols lanes)] := rfl

structure AxesCandidate17 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r17_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r17_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r17_lane"=some (fun i=>i.1.val)

def prepareCandidate17 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate17 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate17,widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate17 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate17 cols lanes (prepareCandidate17 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate17,State.setReg]

theorem safePrepareCandidate17 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate17 cols lanes) s := by
  simp [startCandidate17,widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate17 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate17 cols lanes).take 1

def rightCandidate17 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate17 cols lanes).drop 1).take 1

def dotCandidate17 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate17 cols lanes).drop 2

theorem partsCandidate17 (cols lanes : Nat) :
    bodyCandidate17 cols lanes =
      leftCandidate17 cols lanes ++ (rightCandidate17 cols lanes ++ dotCandidate17 cols lanes) := rfl

def GroupCandidate17 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r17_group"=some (fun _=>g)

#axiomsClean widthCandidate17_exact
#axiomsClean partsCandidate17
#axiomsClean preparedCandidate17
#axiomsClean safePrepareCandidate17

end
end VeriTile.Triton.FP.FA4MLA.Decode
