import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Dot

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrix10 (s : State Word) (g : Nat) : Values Word .bf16 [rows,lanes] :=
  fun i => (s.mem "vto_copy_1" (addressLeft10 g i)).read .bf16

def keyMatrix10 (s : State Word) (g : Nat) : Values Word .bf16 [lanes,cols] :=
  fun i => (s.mem "input3" (addressRight10 g i)).read .bf16

structure DotStep10 (rest : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyOriginal10 rows cols lanes)
    (s.setReg "r10_group" .nat [] (fun _=>g)) t
  axes : AxesOriginal10 rows cols lanes t
  output : ∀ i : TileIndex [rows,cols], t.mem "vbmm_1" (dotAddress10 g i) =
    dotCell10 rest (queryMatrix10 (lanes:=lanes) s g) (keyMatrix10 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "vbmm_1" ∨ i < g*65536 ∨ (g+1)*65536 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDot10 in
theorem original_dot_step10 (rest : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesOriginal10 rows cols lanes s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 512)
    (groupFit : g < 16) (qBound : 262144 ≤ b "vto_copy_1") (kBound : 131072 ≤ b "input3")
    (out : 1048576 ≤ b "vbmm_1") : ∃ t, DotStep10 rest b rows cols lanes g s t := by
  let initial := s.setReg "r10_group" .nat [] (fun _=>g)
  have a0 : AxesOriginal10 rows cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupOriginal10 g initial := by simp [initial,GroupOriginal10,State.setReg]
  let first := loadLeft10 rows cols lanes initial g
  have tr0 : Trace (model rest) b (leftOriginal10 rows cols lanes) initial first :=
    traceLeft10 rest rows cols lanes initial g a0 g0 b qBound
  have a1 : AxesOriginal10 rows cols lanes first := by
    constructor <;> simp [first,loadLeft10,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupOriginal10 g first := by
    change first.regs .nat [] "r10_group"=some (fun _=>g)
    simpa [first,loadLeft10,State.setReg] using g0
  let both := loadRight10 rows cols lanes first g
  have tr1 : Trace (model rest) b (rightOriginal10 rows cols lanes) first both :=
    traceRight10 rest rows cols lanes first g a1 g1 b kBound
  have a2 : AxesOriginal10 rows cols lanes both := by
    constructor <;> simp [both,loadRight10,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupOriginal10 g both := by
    change both.regs .nat [] "r10_group"=some (fun _=>g)
    simpa [both,loadRight10,State.setReg] using g1
  let left : Values Word .bf16 [rows,lanes] := queryMatrix10 s g
  let right : Values Word .bf16 [lanes,cols] := keyMatrix10 s g
  have leftReady : both.regs .bf16 [rows,lanes] "r10_left" = some left := by
    simp [both,first,loadRight10,loadLeft10,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .bf16 [lanes,cols] "r10_right" = some right := by
    simp [both,first,loadRight10,loadLeft10,initial,State.setReg,right]
    rfl
  let t := runDot10 rest rows cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotOriginal10 rows cols lanes) both t.val :=
    ⟨t.property,safeDot10 rest rows cols lanes both g a2 g2 left right leftReady rightReady b rowsFit colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axes10 rest rows cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsOriginal10]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_at10 rest rows cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "vbmm_1" ∨ ∀ j : TileIndex [rows,cols],
        j ∈ TileShape.allIndices [rows,cols] → i ≠ dotAddress10 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddress10 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddress10 at equal
        omega
    exact dot_frame10 rest rows cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean original_dot_step10
end
end VeriTile.Triton.FP.FA4MLA.Prefill
