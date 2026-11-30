import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2Setup

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddress2 (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+i.1.val*128+i.2.1.val

def dotCell2 (rest : Algebra Word) (left : Values Word .real [rows,lanes])
    (right : Values Word .real [lanes,cols]) (i : TileIndex [rows,cols]) : Cell Word :=
  Cell.mk .real (values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i)

def runDot2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r2_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r2_right"=some right) :
    {t : State Word // run (model rest) (dotCandidate2 rows cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupCandidate2 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotCandidate2,bodyCandidate2,widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDot2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r2_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r2_right"=some right)
    (b : RegionName→Nat) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128) (groupFit : g < 8)
    (capacity : 131072 ≤ b "candidate_vbmm") :
    Safety.traceSafeList (model rest) b (dotCandidate2 rows cols lanes) s := by
  have groupReg := group
  unfold GroupCandidate2 at groupReg
  simp [dotCandidate2,bodyCandidate2,widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem dotAddress2_injective (g : Nat) (colsFit : cols ≤ 128) :
    Function.Injective (dotAddress2 g : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddress2] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_at2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r2_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r2_right"=some right)
    (colsFit : cols ≤ 128) (i : TileIndex [rows,cols]) :
    (runDot2 rest rows cols lanes s g axes group left right lhs rhs).val.mem "candidate_vbmm" (dotAddress2 g i) =
      dotCell2 rest left right i := by
  simp only [runDot2]
  exact State.scatter_readback "candidate_vbmm" (dotAddress2 g) (dotCell2 rest left right) _ i
    (dotAddress2_injective g colsFit)

theorem dot_frame2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r2_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r2_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm" ∨ ∀ i : TileIndex [rows,cols], i ∈ TileShape.allIndices [rows,cols] → offset ≠ dotAddress2 g i) :
    (runDot2 rest rows cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDot2]
  exact State.scatter_frame "candidate_vbmm" (dotAddress2 g) (dotCell2 rest left right) _ r offset outside _

theorem dot_axes2 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate2 rows cols lanes s) (group : GroupCandidate2 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r2_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r2_right"=some right) :
    AxesCandidate2 rows cols lanes (runDot2 rest rows cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDot2,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDot2
#axiomsClean dot_at2
#axiomsClean dot_frame2
#axiomsClean dot_axes2
end
end VeriTile.Triton.FP.FA4MLA.Prefill
