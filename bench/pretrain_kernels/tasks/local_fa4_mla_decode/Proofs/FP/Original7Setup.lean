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

def widthOriginal7 (cols lanes : Nat) : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  triton {
    r7_row = tl.arange($(1))
    r7_col = tl.arange($(cols))
    r7_lane = tl.arange($(lanes))
    for r7_group in range($(32)) {
      r7_left = tl.load($(vto_copy_1_ptr) + (((((((r7_group % $(32)) * $(256)) + (r7_row[:, None] * $(256)) + r7_lane[None, :]) / $(2048)) % $(4)) * $(2048)) + ((((((r7_group % $(32)) * $(256)) + (r7_row[:, None] * $(256)) + r7_lane[None, :]) / $(256)) % $(8)) * $(256)) + ((((r7_group % $(32)) * $(256)) + (r7_row[:, None] * $(256)) + r7_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r7_right = tl.load($(input3_ptr) + (((((((r7_group % $(32)) * $(131072)) + (r7_lane[:, None] * $(512)) + r7_col[None, :]) / $(1048576)) % $(4)) * $(131072)) + ((((((r7_group % $(32)) * $(131072)) + (r7_lane[:, None] * $(512)) + r7_col[None, :]) / $(512)) % $(256)) * $(512)) + ((((r7_group % $(32)) * $(131072)) + (r7_lane[:, None] * $(512)) + r7_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r7_value = tl.dot(r7_left, r7_right)
      r7_value = r7_value.to(tl.bfloat16)
      tl.store($(vbmm_1_ptr) + ((r7_group * $(512)) + (r7_row[:, None] * $(512)) + r7_col[None, :]), r7_value)
    }
  }

theorem widthOriginal7_exact : widthOriginal7 512 256=original7 := rfl

def startOriginal7 (cols lanes : Nat) := (widthOriginal7 cols lanes).surfaceBody.take 3

def bodyOriginal7 (cols lanes : Nat) : List ComputeStmt :=
  match ((widthOriginal7 cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal7 (cols lanes : Nat) :
    (widthOriginal7 cols lanes).surfaceBody = startOriginal7 cols lanes ++
      [.forRangeDyn "r7_group" (.constNat 0) (.constNat 32) (.constNat 1) (bodyOriginal7 cols lanes)] := rfl

structure AxesOriginal7 (cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [1] "r7_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r7_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r7_lane"=some (fun i=>i.1.val)

def prepareOriginal7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal7 cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal7,widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) :
    AxesOriginal7 cols lanes (prepareOriginal7 rest cols lanes s).val := by
  constructor <;> simp [prepareOriginal7,State.setReg]

theorem safePrepareOriginal7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal7 cols lanes) s := by
  simp [startOriginal7,widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftOriginal7 (cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal7 cols lanes).take 1

def rightOriginal7 (cols lanes : Nat) : List ComputeStmt :=
  ((bodyOriginal7 cols lanes).drop 1).take 1

def dotOriginal7 (cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal7 cols lanes).drop 2

theorem partsOriginal7 (cols lanes : Nat) :
    bodyOriginal7 cols lanes =
      leftOriginal7 cols lanes ++ (rightOriginal7 cols lanes ++ dotOriginal7 cols lanes) := rfl

def GroupOriginal7 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r7_group"=some (fun _=>g)

#axiomsClean widthOriginal7_exact
#axiomsClean partsOriginal7
#axiomsClean preparedOriginal7
#axiomsClean safePrepareOriginal7

end
end VeriTile.Triton.FP.FA4MLA.Decode
