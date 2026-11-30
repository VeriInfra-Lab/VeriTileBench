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

def widthCandidate47 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  triton {
    r47_row = tl.arange($(1))
    r47_col = tl.arange($(cols))
    r47_lane = tl.arange($(lanes))
    for r47_group in range($(8)) {
      r47_left = tl.load($(candidate_vto_copy_15_ptr) + (((((((r47_group % $(8)) * $(64)) + (r47_row[:, None] * $(64)) + r47_lane[None, :]) / $(64)) % $(8)) * $(64)) + ((((r47_group % $(8)) * $(64)) + (r47_row[:, None] * $(64)) + r47_lane[None, :]) % $(64))), dtype=tl.float32)
      r47_right = tl.load($(candidate_vto_copy_16_ptr) + ((((((r47_group % $(8)) * $(16384)) + (r47_lane[:, None] * $(256)) + r47_col[None, :]) % $(256)) * $(64)) + (((((r47_group % $(8)) * $(16384)) + (r47_lane[:, None] * $(256)) + r47_col[None, :]) / $(256)) % $(64))), dtype=tl.float32)
      r47_value = tl.dot(r47_left, r47_right)
      r47_value = r47_value.to(tl.float32)
      tl.store($(candidate_vbmm_6_ptr) + ((r47_group * $(256)) + (r47_row[:, None] * $(256)) + r47_col[None, :]), r47_value)
    }
  }

theorem widthCandidate47_exact : widthCandidate47 256 64=candidate47 := rfl

def startCandidate47 (cols lanes : Nat) := (widthCandidate47 cols lanes).surfaceBody.take 3

def bodyCandidate47 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate47 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate47 (cols lanes : Nat) :
    (widthCandidate47 cols lanes).surfaceBody = startCandidate47 cols lanes ++
      [.forRangeDyn "r47_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate47 cols lanes)] := rfl

structure AxesCandidate47 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r47_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r47_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r47_lane"=some (fun i=>i.1.val)

def prepareCandidate47 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate47 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate47,widthCandidate47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate47 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate47 cols lanes (prepareCandidate47 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate47,State.setReg]

theorem safePrepareCandidate47 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate47 cols lanes) s := by
  simp [startCandidate47,widthCandidate47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate47 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate47 cols lanes).take 1

def rightCandidate47 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate47 cols lanes).drop 1).take 1

def dotCandidate47 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate47 cols lanes).drop 2

theorem partsCandidate47 (cols lanes : Nat) :
    bodyCandidate47 cols lanes =
      leftCandidate47 cols lanes ++ (rightCandidate47 cols lanes ++ dotCandidate47 cols lanes) := rfl

def GroupCandidate47 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r47_group"=some (fun _=>g)

#axiomsClean widthCandidate47_exact
#axiomsClean partsCandidate47
#axiomsClean preparedCandidate47
#axiomsClean safePrepareCandidate47

end
end VeriTile.Triton.FP.FA4MLA.Decode
