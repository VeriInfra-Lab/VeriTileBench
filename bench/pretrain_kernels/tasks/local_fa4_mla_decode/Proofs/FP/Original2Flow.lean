import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Dot

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrixOrig2 (s : State Word) (g : Nat) : Values Word .bf16 [1,lanes] :=
  fun i => (s.mem "vcat" (addressLeftOrig2 g i)).read .bf16

def keyMatrixOrig2 (s : State Word) (g : Nat) : Values Word .bf16 [lanes,cols] :=
  fun i => (s.mem "vcat_1" (addressRightOrig2 g i)).read .bf16

structure DotStepOrig2 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyOriginal2 cols lanes)
    (s.setReg "r2_group" .nat [] (fun _=>g)) t
  axes : AxesOriginal2 cols lanes t
  output : ∀ i : TileIndex [1,cols], t.mem "vbmm" (dotAddressOrig2 g i) =
    dotCellOrig2 rest (queryMatrixOrig2 (lanes:=lanes) s g) (keyMatrixOrig2 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "vbmm" ∨ i < g*256 ∨ (g+1)*256 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDotOrig2 in
theorem original_dot_stepOrig2 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesOriginal2 cols lanes s) (colsFit : cols ≤ 256)
    (groupFit : g < 32) (qBound : 18432 ≤ b "vcat") (kBound : 589824 ≤ b "vcat_1")
    (out : 8192 ≤ b "vbmm") : ∃ t, DotStepOrig2 rest b cols lanes g s t := by
  let initial := s.setReg "r2_group" .nat [] (fun _=>g)
  have a0 : AxesOriginal2 cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupOriginal2 g initial := by simp [initial,GroupOriginal2,State.setReg]
  let first := loadLeftOrig2 cols lanes initial g
  have tr0 : Trace (model rest) b (leftOriginal2 cols lanes) initial first :=
    traceLeftOrig2 rest cols lanes initial g a0 g0 b qBound
  have a1 : AxesOriginal2 cols lanes first := by
    constructor <;> simp [first,loadLeftOrig2,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupOriginal2 g first := by
    change first.regs .nat [] "r2_group"=some (fun _=>g)
    simpa [first,loadLeftOrig2,State.setReg] using g0
  let both := loadRightOrig2 cols lanes first g
  have tr1 : Trace (model rest) b (rightOriginal2 cols lanes) first both :=
    traceRightOrig2 rest cols lanes first g a1 g1 b kBound
  have aOrig2 : AxesOriginal2 cols lanes both := by
    constructor <;> simp [both,loadRightOrig2,State.setReg,a1.row,a1.col,a1.reduction]
  have gOrig2 : GroupOriginal2 g both := by
    change both.regs .nat [] "r2_group"=some (fun _=>g)
    simpa [both,loadRightOrig2,State.setReg] using g1
  let left : Values Word .bf16 [1,lanes] := queryMatrixOrig2 s g
  let right : Values Word .bf16 [lanes,cols] := keyMatrixOrig2 s g
  have leftReady : both.regs .bf16 [1,lanes] "r2_left" = some left := by
    simp [both,first,loadRightOrig2,loadLeftOrig2,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .bf16 [lanes,cols] "r2_right" = some right := by
    simp [both,first,loadRightOrig2,loadLeftOrig2,initial,State.setReg,right]
    rfl
  let t := runDotOrig2 rest cols lanes both g aOrig2 gOrig2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotOriginal2 cols lanes) both t.val :=
    ⟨t.property,safeDotOrig2 rest cols lanes both g aOrig2 gOrig2 left right leftReady rightReady b colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axesOrig2 rest cols lanes both g aOrig2 gOrig2 left right leftReady rightReady,?_,?_⟩
  · rw [partsOriginal2]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_atOrig2 rest cols lanes both g aOrig2 gOrig2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "vbmm" ∨ ∀ j : TileIndex [1,cols],
        j ∈ TileShape.allIndices [1,cols] → i ≠ dotAddressOrig2 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddressOrig2 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddressOrig2 at equal
        omega
    exact dot_frameOrig2 rest cols lanes both g aOrig2 gOrig2 left right leftReady rightReady r i outside

#axiomsClean original_dot_stepOrig2
end
end VeriTile.Triton.FP.FA4MLA.Decode
