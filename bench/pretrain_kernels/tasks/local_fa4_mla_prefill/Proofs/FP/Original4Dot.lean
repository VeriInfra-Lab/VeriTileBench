import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original4Setup

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddress4 (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+i.1.val*128+i.2.1.val

def dotCell4 (rest : Algebra Word) (left : Values Word .bf16 [rows,lanes])
    (right : Values Word .bf16 [lanes,cols]) (i : TileIndex [rows,cols]) : Cell Word :=
  Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i))

def runDot4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r4_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r4_right"=some right) :
    {t : State Word // run (model rest) (dotOriginal4 rows cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupOriginal4 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotOriginal4,bodyOriginal4,widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDot4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r4_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r4_right"=some right)
    (b : RegionName→Nat) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128) (groupFit : g < 16)
    (capacity : 262144 ≤ b "vbmm") :
    Safety.traceSafeList (model rest) b (dotOriginal4 rows cols lanes) s := by
  have groupReg := group
  unfold GroupOriginal4 at groupReg
  simp [dotOriginal4,bodyOriginal4,widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem dotAddress4_injective (g : Nat) (colsFit : cols ≤ 128) :
    Function.Injective (dotAddress4 g : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddress4] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_at4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r4_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r4_right"=some right)
    (colsFit : cols ≤ 128) (i : TileIndex [rows,cols]) :
    (runDot4 rest rows cols lanes s g axes group left right lhs rhs).val.mem "vbmm" (dotAddress4 g i) =
      dotCell4 rest left right i := by
  simp only [runDot4]
  exact State.scatter_readback "vbmm" (dotAddress4 g) (dotCell4 rest left right) _ i
    (dotAddress4_injective g colsFit)

theorem dot_frame4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r4_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r4_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "vbmm" ∨ ∀ i : TileIndex [rows,cols], i ∈ TileShape.allIndices [rows,cols] → offset ≠ dotAddress4 g i) :
    (runDot4 rest rows cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDot4]
  exact State.scatter_frame "vbmm" (dotAddress4 g) (dotCell4 rest left right) _ r offset outside _

theorem dot_axes4 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesOriginal4 rows cols lanes s) (group : GroupOriginal4 g s)
    (left : Values Word .bf16 [rows,lanes]) (right : Values Word .bf16 [lanes,cols])
    (lhs : s.regs .bf16 [rows,lanes] "r4_left"=some left)
    (rhs : s.regs .bf16 [lanes,cols] "r4_right"=some right) :
    AxesOriginal4 rows cols lanes (runDot4 rest rows cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDot4,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDot4
#axiomsClean dot_at4
#axiomsClean dot_frame4
#axiomsClean dot_axes4
end
end VeriTile.Triton.FP.FA4MLA.Prefill
