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

def widthCandidate32 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vto_copy_11_ptr : RegionName := "candidate_vto_copy_11"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  triton {
    r32_row = tl.arange($(1))
    r32_col = tl.arange($(cols))
    r32_lane = tl.arange($(lanes))
    for r32_group in range($(8)) {
      r32_left = tl.load($(candidate_vto_copy_10_ptr) + (((((((r32_group % $(8)) * $(64)) + (r32_row[:, None] * $(64)) + r32_lane[None, :]) / $(64)) % $(8)) * $(64)) + ((((r32_group % $(8)) * $(64)) + (r32_row[:, None] * $(64)) + r32_lane[None, :]) % $(64))), dtype=tl.float32)
      r32_right = tl.load($(candidate_vto_copy_11_ptr) + ((((((r32_group % $(8)) * $(16384)) + (r32_lane[:, None] * $(256)) + r32_col[None, :]) % $(256)) * $(64)) + (((((r32_group % $(8)) * $(16384)) + (r32_lane[:, None] * $(256)) + r32_col[None, :]) / $(256)) % $(64))), dtype=tl.float32)
      r32_value = tl.dot(r32_left, r32_right)
      r32_value = r32_value.to(tl.float32)
      tl.store($(candidate_vbmm_4_ptr) + ((r32_group * $(256)) + (r32_row[:, None] * $(256)) + r32_col[None, :]), r32_value)
    }
  }

theorem widthCandidate32_exact : widthCandidate32 256 64=candidate32 := rfl

def startCandidate32 (cols lanes : Nat) := (widthCandidate32 cols lanes).surfaceBody.take 3

def bodyCandidate32 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate32 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate32 (cols lanes : Nat) :
    (widthCandidate32 cols lanes).surfaceBody = startCandidate32 cols lanes ++
      [.forRangeDyn "r32_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate32 cols lanes)] := rfl

structure AxesCandidate32 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r32_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r32_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r32_lane"=some (fun i=>i.1.val)

def prepareCandidate32 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate32 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate32,widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate32 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate32 cols lanes (prepareCandidate32 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate32,State.setReg]

theorem safePrepareCandidate32 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate32 cols lanes) s := by
  simp [startCandidate32,widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate32 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate32 cols lanes).take 1

def rightCandidate32 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate32 cols lanes).drop 1).take 1

def dotCandidate32 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate32 cols lanes).drop 2

theorem partsCandidate32 (cols lanes : Nat) :
    bodyCandidate32 cols lanes =
      leftCandidate32 cols lanes ++ (rightCandidate32 cols lanes ++ dotCandidate32 cols lanes) := rfl

def GroupCandidate32 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r32_group"=some (fun _=>g)

#axiomsClean widthCandidate32_exact
#axiomsClean partsCandidate32
#axiomsClean preparedCandidate32
#axiomsClean safePrepareCandidate32

end
end VeriTile.Triton.FP.FA4MLA.Decode
