import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalSource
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

def widthOriginal10 (rows cols lanes : Nat) : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  triton {
    r10_row = tl.arange($(rows))
    r10_col = tl.arange($(cols))
    r10_lane = tl.arange($(lanes))
    for r10_group in range($(16)) {
      r10_left = tl.load($(vto_copy_1_ptr) + (((((((r10_group % $(16)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(131072)) % $(2)) * $(131072)) + ((((((r10_group % $(16)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r10_group % $(16)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(16)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_right = tl.load($(input3_ptr) + (((((((r10_group % $(16)) * $(65536)) + (r10_lane[:, None] * $(512)) + r10_col[None, :]) / $(524288)) % $(2)) * $(65536)) + ((((((r10_group % $(16)) * $(65536)) + (r10_lane[:, None] * $(512)) + r10_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r10_group % $(16)) * $(65536)) + (r10_lane[:, None] * $(512)) + r10_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r10_value = tl.dot(r10_left, r10_right)
      r10_value = r10_value.to(tl.bfloat16)
      tl.store($(vbmm_1_ptr) + ((r10_group * $(65536)) + (r10_row[:, None] * $(512)) + r10_col[None, :]), r10_value)
    }
  }

theorem widthOriginal10_exact : widthOriginal10 128 512 128=original10 := rfl

def startOriginal10 (rows cols lanes : Nat) := (widthOriginal10 rows cols lanes).surfaceBody.take 3

def bodyOriginal10 (rows cols lanes : Nat) : List ComputeStmt :=
  match ((widthOriginal10 rows cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal10 (rows cols lanes : Nat) :
    (widthOriginal10 rows cols lanes).surfaceBody = startOriginal10 rows cols lanes ++
      [.forRangeDyn "r10_group" (.constNat 0) (.constNat 16) (.constNat 1) (bodyOriginal10 rows cols lanes)] := rfl

structure AxesOriginal10 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r10_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r10_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r10_lane"=some (fun i=>i.1.val)

def prepareOriginal10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal10 rows cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal10,widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    AxesOriginal10 rows cols lanes (prepareOriginal10 rest rows cols lanes s).val := by
  constructor <;> simp [prepareOriginal10,State.setReg]

theorem safePrepareOriginal10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal10 rows cols lanes) s := by
  simp [startOriginal10,widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def leftOriginal10 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal10 rows cols lanes).take 1

def rightOriginal10 (rows cols lanes : Nat) : List ComputeStmt :=
  ((bodyOriginal10 rows cols lanes).drop 1).take 1

def dotOriginal10 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal10 rows cols lanes).drop 2

theorem partsOriginal10 (rows cols lanes : Nat) :
    bodyOriginal10 rows cols lanes =
      leftOriginal10 rows cols lanes ++ (rightOriginal10 rows cols lanes ++ dotOriginal10 rows cols lanes) := rfl

def GroupOriginal10 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r10_group"=some (fun _=>g)

#axiomsClean widthOriginal10_exact
#axiomsClean partsOriginal10
#axiomsClean preparedOriginal10
#axiomsClean safePrepareOriginal10

end
end VeriTile.Triton.FP.FA4MLA.Prefill
