import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Setup

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddress10 (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*65536+i.1.val*512+i.2.1.val

def dotCell10 (rest : Algebra Word) (left : Values Word .bf16 [rows,lanes])
    (right : Values Word .bf16 [lanes,cols]) (i : TileIndex [rows,cols]) : Cell Word :=
  Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i))

def runDot10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r10_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r10_right"=some right) :
    {t : State Word // run (model rest) (dotOriginal10 rows cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupOriginal10 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotOriginal10,bodyOriginal10,widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDot10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r10_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r10_right"=some right)
    (b : RegionName→Nat) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 512) (groupFit : g < 16)
    (capacity : 1048576 ≤ b "vbmm_1") :
    Safety.traceSafeList (model rest) b (dotOriginal10 rows cols lanes) s := by
  have groupReg := group
  unfold GroupOriginal10 at groupReg
  simp [dotOriginal10,bodyOriginal10,widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  exact Nat.lt_of_lt_of_le (by omega) capacity

theorem dotAddress10_injective (g : Nat) (colsFit : cols ≤ 512) :
    Function.Injective (dotAddress10 g : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddress10] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_at10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r10_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r10_right"=some right)
    (colsFit : cols ≤ 512) (i : TileIndex [rows,cols]) :
    (runDot10 rest rows cols lanes s g axes group left right lhs rhs).val.mem "vbmm_1" (dotAddress10 g i) =
      dotCell10 rest left right i := by
  simp only [runDot10]
  exact State.scatter_readback "vbmm_1" (dotAddress10 g) (dotCell10 rest left right) _ i
    (dotAddress10_injective g colsFit)

theorem dot_frame10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r10_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r10_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "vbmm_1" ∨ ∀ i : TileIndex [rows,cols], i ∈ TileShape.allIndices [rows,cols] → offset ≠ dotAddress10 g i) :
    (runDot10 rest rows cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDot10]
  exact State.scatter_frame "vbmm_1" (dotAddress10 g) (dotCell10 rest left right) _ r offset outside _

theorem dot_axes10 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal10 rows cols lanes s) (group : GroupOriginal10 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r10_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r10_right"=some right) :
    AxesOriginal10 rows cols lanes (runDot10 rest rows cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDot10,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDot10
#axiomsClean dot_at10
#axiomsClean dot_frame10
#axiomsClean dot_axes10
end
end VeriTile.Triton.FP.FA4MLA.Prefill
