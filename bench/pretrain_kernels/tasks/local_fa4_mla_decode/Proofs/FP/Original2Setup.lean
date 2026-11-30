import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalSource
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

def widthOriginal2 (cols lanes : Nat) : ComputeKernel :=
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r2_row = tl.arange($(1))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(lanes))
    for r2_group in range($(32)) {
      r2_left = tl.load($(vcat_ptr) + (((((((r2_group % $(32)) * $(576)) + (r2_row[:, None] * $(576)) + r2_lane[None, :]) / $(4608)) % $(4)) * $(4608)) + ((((((r2_group % $(32)) * $(576)) + (r2_row[:, None] * $(576)) + r2_lane[None, :]) / $(576)) % $(8)) * $(576)) + ((((r2_group % $(32)) * $(576)) + (r2_row[:, None] * $(576)) + r2_lane[None, :]) % $(576))), dtype=tl.bfloat16)
      r2_right = tl.load($(vcat_1_ptr) + (((((((r2_group % $(32)) * $(147456)) + (r2_lane[:, None] * $(256)) + r2_col[None, :]) / $(1179648)) % $(4)) * $(147456)) + (((((r2_group % $(32)) * $(147456)) + (r2_lane[:, None] * $(256)) + r2_col[None, :]) % $(256)) * $(576)) + (((((r2_group % $(32)) * $(147456)) + (r2_lane[:, None] * $(256)) + r2_col[None, :]) / $(256)) % $(576))), dtype=tl.bfloat16)
      r2_value = tl.dot(r2_left, r2_right)
      r2_value = r2_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r2_group * $(256)) + (r2_row[:, None] * $(256)) + r2_col[None, :]), r2_value)
    }
  }

theorem widthOriginal2_exact : widthOriginal2 256 576=original2 := rfl

def startOriginal2 (cols lanes : Nat) := (widthOriginal2 cols lanes).surfaceBody.take 3

def bodyOriginal2 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthOriginal2 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal2 (cols lanes : Nat) :
    (widthOriginal2 cols lanes).surfaceBody = startOriginal2 cols lanes ++
      [.forRangeDyn "r2_group" (.constNat 0) (.constNat 32) (.constNat 1) (bodyOriginal2 cols lanes)] := rfl

structure AxesOriginal2 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r2_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r2_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r2_lane"=some (fun i=>i.1.val)

def prepareOriginal2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal2 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal2,widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesOriginal2 cols lanes (prepareOriginal2 rest cols lanes s).val := by
  constructor <;> simp [prepareOriginal2,State.setReg]

theorem safePrepareOriginal2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal2 cols lanes) s := by
  simp [startOriginal2,widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftOriginal2 (cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal2 cols lanes).take 1

def rightOriginal2 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyOriginal2 cols lanes).drop 1).take 1

def dotOriginal2 (cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal2 cols lanes).drop 2

theorem partsOriginal2 (cols lanes : Nat) :
    bodyOriginal2 cols lanes =
      leftOriginal2 cols lanes ++ (rightOriginal2 cols lanes ++ dotOriginal2 cols lanes) := rfl

def GroupOriginal2 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r2_group"=some (fun _=>g)

#axiomsClean widthOriginal2_exact
#axiomsClean partsOriginal2
#axiomsClean preparedOriginal2
#axiomsClean safePrepareOriginal2

end
end VeriTile.Triton.FP.FA4MLA.Decode
