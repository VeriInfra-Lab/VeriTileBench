import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate2Dot

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrix2 (s : State Word) (g : Nat) : Values Word .real [rows,lanes] :=
  fun i => (s.mem "candidate_vto_copy" (addressLeft2 g i)).read .real

def keyMatrix2 (s : State Word) (g : Nat) : Values Word .real [lanes,cols] :=
  fun i => (s.mem "candidate_vto_copy_1" (addressRight2 g i)).read .real

structure DotStep2 (rest : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyCandidate2 rows cols lanes)
    (s.setReg "r2_group" .nat [] (fun _=>g)) t
  axes : AxesCandidate2 rows cols lanes t
  output : ∀ i : TileIndex [rows,cols], t.mem "candidate_vbmm" (dotAddress2 g i) =
    dotCell2 rest (queryMatrix2 (lanes:=lanes) s g) (keyMatrix2 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "candidate_vbmm" ∨ i < g*16384 ∨ (g+1)*16384 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDot2 in
theorem candidate_dot_step2 (rest : Algebra Word) (b : RegionName→Nat) (rows cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate2 rows cols lanes s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (groupFit : g < 8) (qBound : 65536 ≤ b "candidate_vto_copy") (kBound : 8192 ≤ b "candidate_vto_copy_1")
    (out : 131072 ≤ b "candidate_vbmm") : ∃ t, DotStep2 rest b rows cols lanes g s t := by
  let initial := s.setReg "r2_group" .nat [] (fun _=>g)
  have a0 : AxesCandidate2 rows cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupCandidate2 g initial := by simp [initial,GroupCandidate2,State.setReg]
  let first := loadLeft2 rows cols lanes initial g
  have tr0 : Trace (model rest) b (leftCandidate2 rows cols lanes) initial first :=
    traceLeft2 rest rows cols lanes initial g a0 g0 b qBound
  have a1 : AxesCandidate2 rows cols lanes first := by
    constructor <;> simp [first,loadLeft2,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupCandidate2 g first := by
    change first.regs .nat [] "r2_group"=some (fun _=>g)
    simpa [first,loadLeft2,State.setReg] using g0
  let both := loadRight2 rows cols lanes first g
  have tr1 : Trace (model rest) b (rightCandidate2 rows cols lanes) first both :=
    traceRight2 rest rows cols lanes first g a1 g1 b kBound
  have a2 : AxesCandidate2 rows cols lanes both := by
    constructor <;> simp [both,loadRight2,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupCandidate2 g both := by
    change both.regs .nat [] "r2_group"=some (fun _=>g)
    simpa [both,loadRight2,State.setReg] using g1
  let left : Values Word .real [rows,lanes] := queryMatrix2 s g
  let right : Values Word .real [lanes,cols] := keyMatrix2 s g
  have leftReady : both.regs .real [rows,lanes] "r2_left" = some left := by
    simp [both,first,loadRight2,loadLeft2,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .real [lanes,cols] "r2_right" = some right := by
    simp [both,first,loadRight2,loadLeft2,initial,State.setReg,right]
    rfl
  let t := runDot2 rest rows cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotCandidate2 rows cols lanes) both t.val :=
    ⟨t.property,safeDot2 rest rows cols lanes both g a2 g2 left right leftReady rightReady b rowsFit colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axes2 rest rows cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsCandidate2]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_at2 rest rows cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "candidate_vbmm" ∨ ∀ j : TileIndex [rows,cols],
        j ∈ TileShape.allIndices [rows,cols] → i ≠ dotAddress2 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddress2 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddress2 at equal
        omega
    exact dot_frame2 rest rows cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean candidate_dot_step2
end
end VeriTile.Triton.FP.FA4MLA.Prefill
