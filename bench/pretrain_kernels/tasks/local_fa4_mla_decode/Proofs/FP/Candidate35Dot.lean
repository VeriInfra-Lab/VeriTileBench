import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate35Setup

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices values

def dotAddress35 (g : Nat) (i : TileIndex [1,cols]) : Nat :=
  g*256+i.2.1.val

def dotCell35 (rest : Algebra Word) (left : Values Word .real [1,lanes])
    (right : Values Word .real [lanes,cols]) (i : TileIndex [1,cols]) : Cell Word :=
  Cell.mk .real (values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i)

def runDot35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (left : Values Word .real [1,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [1,lanes] "r35_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r35_right"=some right) :
    {t : State Word // run (model rest) (dotCandidate35 cols lanes) s=some t} := by
  have groupReg := group
  unfold GroupCandidate35 at groupReg
  refine ⟨?_,?_⟩
  swap
  simp [dotCandidate35,bodyCandidate35,widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    axes.row,axes.col,groupReg,lhs,rhs]
  try rfl

theorem safeDot35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (left : Values Word .real [1,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [1,lanes] "r35_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r35_right"=some right)
    (b : RegionName→Nat) (colsFit : cols ≤ 256) (groupFit : g < 8)
    (capacity : 2048 ≤ b "candidate_vbmm_5") :
    Safety.traceSafeList (model rest) b (dotCandidate35 cols lanes) s := by
  have groupReg := group
  unfold GroupCandidate35 at groupReg
  simp [dotCandidate35,bodyCandidate35,widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem dotAddress35_injective (g : Nat) (colsFit : cols ≤ 256) :
    Function.Injective (dotAddress35 g : TileIndex [1,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [dotAddress35] at same
  have r : ri = rj := Fin.ext (by omega)
  have c : ci = cj := Fin.ext (by omega)
  rw [r,c]

theorem dot_at35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (left : Values Word .real [1,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [1,lanes] "r35_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r35_right"=some right)
    (colsFit : cols ≤ 256) (i : TileIndex [1,cols]) :
    (runDot35 rest cols lanes s g axes group left right lhs rhs).val.mem "candidate_vbmm_5" (dotAddress35 g i) =
      dotCell35 rest left right i := by
  simp only [runDot35]
  exact State.scatter_readback "candidate_vbmm_5" (dotAddress35 g) (dotCell35 rest left right) _ i
    (dotAddress35_injective g colsFit)

theorem dot_frame35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (left : Values Word .real [1,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [1,lanes] "r35_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r35_right"=some right) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm_5" ∨ ∀ i : TileIndex [1,cols], i ∈ TileShape.allIndices [1,cols] → offset ≠ dotAddress35 g i) :
    (runDot35 rest cols lanes s g axes group left right lhs rhs).val.mem r offset=s.mem r offset := by
  simp only [runDot35]
  exact State.scatter_frame "candidate_vbmm_5" (dotAddress35 g) (dotCell35 rest left right) _ r offset outside _

theorem dot_axes35 (rest : Algebra Word) (cols lanes : Nat) (s : State Word) (g : Nat)
    (axes : AxesCandidate35 cols lanes s) (group : GroupCandidate35 g s)
    (left : Values Word .real [1,lanes]) (right : Values Word .real [lanes,cols])
    (lhs : s.regs .real [1,lanes] "r35_left"=some left)
    (rhs : s.regs .real [lanes,cols] "r35_right"=some right) :
    AxesCandidate35 cols lanes (runDot35 rest cols lanes s g axes group left right lhs rhs).val := by
  constructor <;> simp [runDot35,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

#axiomsClean safeDot35
#axiomsClean dot_at35
#axiomsClean dot_frame35
#axiomsClean dot_axes35
end
end VeriTile.Triton.FP.FA4MLA.Decode
