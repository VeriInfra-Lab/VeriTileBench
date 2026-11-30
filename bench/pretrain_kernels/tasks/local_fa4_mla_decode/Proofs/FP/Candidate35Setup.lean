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

def widthCandidate35 (cols lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_12_ptr : RegionName := "candidate_vto_copy_12"
  let candidate_vto_copy_13_ptr : RegionName := "candidate_vto_copy_13"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  triton {
    r35_row = tl.arange($(1))
    r35_col = tl.arange($(cols))
    r35_lane = tl.arange($(lanes))
    for r35_group in range($(8)) {
      r35_left = tl.load($(candidate_vto_copy_12_ptr) + (((((((r35_group % $(8)) * $(512)) + (r35_row[:, None] * $(512)) + r35_lane[None, :]) / $(512)) % $(8)) * $(512)) + ((((r35_group % $(8)) * $(512)) + (r35_row[:, None] * $(512)) + r35_lane[None, :]) % $(512))), dtype=tl.float32)
      r35_right = tl.load($(candidate_vto_copy_13_ptr) + ((((((r35_group % $(8)) * $(131072)) + (r35_lane[:, None] * $(256)) + r35_col[None, :]) % $(256)) * $(512)) + (((((r35_group % $(8)) * $(131072)) + (r35_lane[:, None] * $(256)) + r35_col[None, :]) / $(256)) % $(512))), dtype=tl.float32)
      r35_value = tl.dot(r35_left, r35_right)
      r35_value = r35_value.to(tl.float32)
      tl.store($(candidate_vbmm_5_ptr) + ((r35_group * $(256)) + (r35_row[:, None] * $(256)) + r35_col[None, :]), r35_value)
    }
  }

theorem widthCandidate35_exact : widthCandidate35 256 512=candidate35 := rfl

def startCandidate35 (cols lanes : Nat) := (widthCandidate35 cols lanes).surfaceBody.take 3

def bodyCandidate35 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthCandidate35 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitCandidate35 (cols lanes : Nat) :
    (widthCandidate35 cols lanes).surfaceBody = startCandidate35 cols lanes ++
      [.forRangeDyn "r35_group" (.constNat 0) (.constNat 8) (.constNat 1) (bodyCandidate35 cols lanes)] := rfl

structure AxesCandidate35 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r35_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r35_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r35_lane"=some (fun i=>i.1.val)

def prepareCandidate35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startCandidate35 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startCandidate35,widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedCandidate35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesCandidate35 cols lanes (prepareCandidate35 rest cols lanes s).val := by
  constructor <;> simp [prepareCandidate35,State.setReg]

theorem safePrepareCandidate35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startCandidate35 cols lanes) s := by
  simp [startCandidate35,widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftCandidate35 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate35 cols lanes).take 1

def rightCandidate35 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyCandidate35 cols lanes).drop 1).take 1

def dotCandidate35 (cols lanes : Nat) : List ComputeStmt :=
  (bodyCandidate35 cols lanes).drop 2

theorem partsCandidate35 (cols lanes : Nat) :
    bodyCandidate35 cols lanes =
      leftCandidate35 cols lanes ++ (rightCandidate35 cols lanes ++ dotCandidate35 cols lanes) := rfl

def GroupCandidate35 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r35_group"=some (fun _=>g)

#axiomsClean widthCandidate35_exact
#axiomsClean partsCandidate35
#axiomsClean preparedCandidate35
#axiomsClean safePrepareCandidate35

end
end VeriTile.Triton.FP.FA4MLA.Decode
