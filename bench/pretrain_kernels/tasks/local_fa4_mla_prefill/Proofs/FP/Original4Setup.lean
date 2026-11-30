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

def widthOriginal4 (rows cols lanes : Nat) : ComputeKernel :=
  let vcat_ptr : RegionName := "vcat"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r4_row = tl.arange($(rows))
    r4_col = tl.arange($(cols))
    r4_lane = tl.arange($(lanes))
    for r4_group in range($(16)) {
      r4_left = tl.load($(vcat_ptr) + (((((((r4_group % $(16)) * $(73728)) + (r4_row[:, None] * $(576)) + r4_lane[None, :]) / $(589824)) % $(2)) * $(589824)) + ((((((r4_group % $(16)) * $(73728)) + (r4_row[:, None] * $(576)) + r4_lane[None, :]) / $(576)) % $(128)) * $(4608)) + ((((((r4_group % $(16)) * $(73728)) + (r4_row[:, None] * $(576)) + r4_lane[None, :]) / $(73728)) % $(8)) * $(576)) + ((((r4_group % $(16)) * $(73728)) + (r4_row[:, None] * $(576)) + r4_lane[None, :]) % $(576))), dtype=tl.bfloat16)
      r4_right = tl.load($(vcat_1_ptr) + (((((((r4_group % $(16)) * $(73728)) + (r4_lane[:, None] * $(128)) + r4_col[None, :]) / $(589824)) % $(2)) * $(73728)) + (((((r4_group % $(16)) * $(73728)) + (r4_lane[:, None] * $(128)) + r4_col[None, :]) % $(128)) * $(576)) + (((((r4_group % $(16)) * $(73728)) + (r4_lane[:, None] * $(128)) + r4_col[None, :]) / $(128)) % $(576))), dtype=tl.bfloat16)
      r4_value = tl.dot(r4_left, r4_right)
      r4_value = r4_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r4_group * $(16384)) + (r4_row[:, None] * $(128)) + r4_col[None, :]), r4_value)
    }
  }

theorem widthOriginal4_exact : widthOriginal4 128 128 576=original4 := rfl

def startOriginal4 (rows cols lanes : Nat) := (widthOriginal4 rows cols lanes).surfaceBody.take 3

def bodyOriginal4 (rows cols lanes : Nat) : List ComputeStmt :=
  match ((widthOriginal4 rows cols lanes).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem splitOriginal4 (rows cols lanes : Nat) :
    (widthOriginal4 rows cols lanes).surfaceBody = startOriginal4 rows cols lanes ++
      [.forRangeDyn "r4_group" (.constNat 0) (.constNat 16) (.constNat 1) (bodyOriginal4 rows cols lanes)] := rfl

structure AxesOriginal4 (rows cols lanes : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r4_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r4_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [lanes] "r4_lane"=some (fun i=>i.1.val)

def prepareOriginal4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (startOriginal4 rows cols lanes) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [startOriginal4,widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
  try rfl

theorem preparedOriginal4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) :
    AxesOriginal4 rows cols lanes (prepareOriginal4 rest rows cols lanes s).val := by
  constructor <;> simp [prepareOriginal4,State.setReg]

theorem safePrepareOriginal4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (startOriginal4 rows cols lanes) s := by
  simp [startOriginal4,widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]


def leftOriginal4 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal4 rows cols lanes).take 1

def rightOriginal4 (rows cols lanes : Nat) : List ComputeStmt :=
  ((bodyOriginal4 rows cols lanes).drop 1).take 1

def dotOriginal4 (rows cols lanes : Nat) : List ComputeStmt :=
  (bodyOriginal4 rows cols lanes).drop 2

theorem partsOriginal4 (rows cols lanes : Nat) :
    bodyOriginal4 rows cols lanes =
      leftOriginal4 rows cols lanes ++ (rightOriginal4 rows cols lanes ++ dotOriginal4 rows cols lanes) := rfl

def GroupOriginal4 (g : Nat) (s : State Word) : Prop :=
  s.regs .nat [] "r4_group"=some (fun _=>g)

#axiomsClean widthOriginal4_exact
#axiomsClean partsOriginal4
#axiomsClean preparedOriginal4
#axiomsClean safePrepareOriginal4

end
end VeriTile.Triton.FP.FA4MLA.Prefill
