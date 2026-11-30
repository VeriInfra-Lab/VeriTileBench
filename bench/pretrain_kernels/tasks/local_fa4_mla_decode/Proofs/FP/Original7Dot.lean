import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Setup

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddressOrig7 (g : Nat) (i : TileIndex [1,cols]) : Nat :=
  g*512+i.2.1.val

def dotCellOrig7 (rest : Algebra Word) (left : Values Word .bf16 [1,lanes])
    (right : Values Word .bf16 [lanes,cols]) (i : TileIndex [1,cols]) : Cell Word :=
  Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i))

def runDotOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r7_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r7_right"=some right) :
    {t : State Word // run (model rest) (dotOriginal7 cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupOriginal7 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotOriginal7,bodyOriginal7,widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDotOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r7_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r7_right"=some right)
    (b : RegionName→Nat) (colsFit : cols ≤ 512) (groupFit : g < 32)
    (capacity : 16384 ≤ b "vbmm_1") :
    Safety.traceSafeList (model rest) b (dotOriginal7 cols lanes) s := by
  have groupReg := group
  unfold GroupOriginal7 at groupReg
  simp [dotOriginal7,bodyOriginal7,widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem dotAddressOrig7_injective (g : Nat) (colsFit : cols ≤ 512) :
    Function.Injective (dotAddressOrig7 g : TileIndex [1,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddressOrig7] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_atOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r7_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r7_right"=some right)
    (colsFit : cols ≤ 512) (i : TileIndex [1,cols]) :
    (runDotOrig7 rest cols lanes s g axes group left right lhs rhs).val.mem "vbmm_1" (dotAddressOrig7 g i) =
      dotCellOrig7 rest left right i := by
  simp only [runDotOrig7]
  exact State.scatter_readback "vbmm_1" (dotAddressOrig7 g) (dotCellOrig7 rest left right) _ i
    (dotAddressOrig7_injective g colsFit)

theorem dot_frameOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r7_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r7_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "vbmm_1" ∨ ∀ i : TileIndex [1,cols], i ∈ TileShape.allIndices [1,cols] → offset ≠ dotAddressOrig7 g i) :
    (runDotOrig7 rest cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDotOrig7]
  exact State.scatter_frame "vbmm_1" (dotAddressOrig7 g) (dotCellOrig7 rest left right) _ r offset outside _

theorem dot_axesOrig7 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal7 cols lanes s) (group : GroupOriginal7 g s)
    (left : Values Word .bf16 [1,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [1,lanes] "r7_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r7_right"=some right) :
    AxesOriginal7 cols lanes (runDotOrig7 rest cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDotOrig7,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDotOrig7
#axiomsClean dot_atOrig7
#axiomsClean dot_frameOrig7
#axiomsClean dot_axesOrig7
end
end VeriTile.Triton.FP.FA4MLA.Decode
