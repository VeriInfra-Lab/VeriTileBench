import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Dot

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrixOrig7 (s : State Word) (g : Nat) : Values Word .bf16 [1,lanes] :=
  fun i => (s.mem "vto_copy_1" (addressLeftOrig7 g i)).read .bf16

def keyMatrixOrig7 (s : State Word) (g : Nat) : Values Word .bf16 [lanes,cols] :=
  fun i => (s.mem "input3" (addressRightOrig7 g i)).read .bf16

structure DotStepOrig7 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyOriginal7 cols lanes)
    (s.setReg "r7_group" .nat [] (fun _=>g)) t
  axes : AxesOriginal7 cols lanes t
  output : ∀ i : TileIndex [1,cols], t.mem "vbmm_1" (dotAddressOrig7 g i) =
    dotCellOrig7 rest (queryMatrixOrig7 (lanes:=lanes) s g) (keyMatrixOrig7 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "vbmm_1" ∨ i < g*512 ∨ (g+1)*512 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDotOrig7 in
theorem original_dot_stepOrig7 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesOriginal7 cols lanes s) (colsFit : cols ≤ 512)
    (groupFit : g < 32) (qBound : 8192 ≤ b "vto_copy_1") (kBound : 524288 ≤ b "input3")
    (out : 16384 ≤ b "vbmm_1") : ∃ t, DotStepOrig7 rest b cols lanes g s t := by
  let initial := s.setReg "r7_group" .nat [] (fun _=>g)
  have a0 : AxesOriginal7 cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupOriginal7 g initial := by simp [initial,GroupOriginal7,State.setReg]
  let first := loadLeftOrig7 cols lanes initial g
  have tr0 : Trace (model rest) b (leftOriginal7 cols lanes) initial first :=
    traceLeftOrig7 rest cols lanes initial g a0 g0 b qBound
  have a1 : AxesOriginal7 cols lanes first := by
    constructor <;> simp [first,loadLeftOrig7,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupOriginal7 g first := by
    change first.regs .nat [] "r7_group"=some (fun _=>g)
    simpa [first,loadLeftOrig7,State.setReg] using g0
  let both := loadRightOrig7 cols lanes first g
  have tr1 : Trace (model rest) b (rightOriginal7 cols lanes) first both :=
    traceRightOrig7 rest cols lanes first g a1 g1 b kBound
  have a2 : AxesOriginal7 cols lanes both := by
    constructor <;> simp [both,loadRightOrig7,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupOriginal7 g both := by
    change both.regs .nat [] "r7_group"=some (fun _=>g)
    simpa [both,loadRightOrig7,State.setReg] using g1
  let left : Values Word .bf16 [1,lanes] := queryMatrixOrig7 s g
  let right : Values Word .bf16 [lanes,cols] := keyMatrixOrig7 s g
  have leftReady : both.regs .bf16 [1,lanes] "r7_left" = some left := by
    simp [both,first,loadRightOrig7,loadLeftOrig7,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .bf16 [lanes,cols] "r7_right" = some right := by
    simp [both,first,loadRightOrig7,loadLeftOrig7,initial,State.setReg,right]
    rfl
  let t := runDotOrig7 rest cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotOriginal7 cols lanes) both t.val :=
    ⟨t.property,safeDotOrig7 rest cols lanes both g a2 g2 left right leftReady rightReady b colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axesOrig7 rest cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsOriginal7]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_atOrig7 rest cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "vbmm_1" ∨ ∀ j : TileIndex [1,cols],
        j ∈ TileShape.allIndices [1,cols] → i ≠ dotAddressOrig7 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddressOrig7 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddressOrig7 at equal
        omega
    exact dot_frameOrig7 rest cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean original_dot_stepOrig7
end
end VeriTile.Triton.FP.FA4MLA.Decode
