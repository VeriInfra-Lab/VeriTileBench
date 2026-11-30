import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Setup

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddressOrig2 (g : Nat) (i : TileIndex [1,cols]) : Nat :=
  g*256+i.2.1.val

def dotCellOrig2 (rest : Algebra Word) (left : Values Word .bf16 [1,lanes])
    (right : Values Word .bf16 [lanes,cols]) (i : TileIndex [1,cols]) : Cell Word :=
  Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i))

def runDotOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r2_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r2_right"=some right) :
    {t : State Word // run (model rest) (dotOriginal2 cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupOriginal2 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotOriginal2,bodyOriginal2,widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDotOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r2_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r2_right"=some right)
    (b : RegionName→Nat) (colsFit : cols ≤ 256) (groupFit : g < 32)
    (capacity : 8192 ≤ b "vbmm") :
    Safety.traceSafeList (model rest) b (dotOriginal2 cols lanes) s := by
  have groupReg := group
  unfold GroupOriginal2 at groupReg
  simp [dotOriginal2,bodyOriginal2,widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  intro i
  have hi := i.isLt
  exact Nat.lt_of_lt_of_le (by omega) capacity

theorem dotAddressOrig2_injective (g : Nat) (colsFit : cols ≤ 256) :
    Function.Injective (dotAddressOrig2 g : TileIndex [1,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddressOrig2] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_atOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r2_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r2_right"=some right)
    (colsFit : cols ≤ 256) (i : TileIndex [1,cols]) :
    (runDotOrig2 rest cols lanes s g axes group left right lhs rhs).val.mem "vbmm" (dotAddressOrig2 g i) =
      dotCellOrig2 rest left right i := by
  simp only [runDotOrig2]
  exact State.scatter_readback "vbmm" (dotAddressOrig2 g) (dotCellOrig2 rest left right) _ i
    (dotAddressOrig2_injective g colsFit)

theorem dot_frameOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r2_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r2_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "vbmm" ∨ ∀ i : TileIndex [1,cols], i ∈ TileShape.allIndices [1,cols] → offset ≠ dotAddressOrig2 g i) :
    (runDotOrig2 rest cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDotOrig2]
  exact State.scatter_frame "vbmm" (dotAddressOrig2 g) (dotCellOrig2 rest left right) _ r offset outside _

theorem dot_axesOrig2 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal2 cols lanes s) (group : GroupOriginal2 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r2_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r2_right"=some right) :
    AxesOriginal2 cols lanes (runDotOrig2 rest cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDotOrig2,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDotOrig2
#axiomsClean dot_atOrig2
#axiomsClean dot_frameOrig2
#axiomsClean dot_axesOrig2
end
end VeriTile.Triton.FP.FA4MLA.Decode
