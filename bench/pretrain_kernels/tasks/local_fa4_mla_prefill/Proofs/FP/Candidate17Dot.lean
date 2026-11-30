import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate17Setup

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddress17 (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g*16384+i.1.val*128+i.2.1.val

def dotCell17 (rest : Algebra Word) (left : Values Word .real [rows,lanes])
    (right : Values Word .real [lanes,cols]) (i : TileIndex [rows,cols]) : Cell Word :=
  Cell.mk .real (values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i)

def runDot17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r17_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r17_right"=some right) :
    {t : State Word // run (model rest) (dotCandidate17 rows cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupCandidate17 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotCandidate17,bodyCandidate17,widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDot17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r17_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r17_right"=some right)
    (b : RegionName→Nat) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128) (groupFit : g < 8)
    (capacity : 131072 ≤ b "candidate_vbmm_2") :
    Safety.traceSafeList (model rest) b (dotCandidate17 rows cols lanes) s := by
  have groupReg := group
  unfold GroupCandidate17 at groupReg
  simp [dotCandidate17,bodyCandidate17,widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem dotAddress17_injective (g : Nat) (colsFit : cols ≤ 128) :
    Function.Injective (dotAddress17 g : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddress17] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_at17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r17_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r17_right"=some right)
    (colsFit : cols ≤ 128) (i : TileIndex [rows,cols]) :
    (runDot17 rest rows cols lanes s g axes group left right lhs rhs).val.mem "candidate_vbmm_2" (dotAddress17 g i) =
      dotCell17 rest left right i := by
  simp only [runDot17]
  exact State.scatter_readback "candidate_vbmm_2" (dotAddress17 g) (dotCell17 rest left right) _ i
    (dotAddress17_injective g colsFit)

theorem dot_frame17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r17_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r17_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm_2" ∨ ∀ i : TileIndex [rows,cols], i ∈ TileShape.allIndices [rows,cols] → offset ≠ dotAddress17 g i) :
    (runDot17 rest rows cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDot17]
  exact State.scatter_frame "candidate_vbmm_2" (dotAddress17 g) (dotCell17 rest left right) _ r offset outside _

theorem dot_axes17 (rest : Algebra Word) (rows cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate17 rows cols lanes s) (group : GroupCandidate17 g s)
    (left : Values Word .real [rows,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [rows,lanes] "r17_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r17_right"=some right) :
    AxesCandidate17 rows cols lanes (runDot17 rest rows cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDot17,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDot17
#axiomsClean dot_at17
#axiomsClean dot_frame17
#axiomsClean dot_axes17
end
end VeriTile.Triton.FP.FA4MLA.Prefill
