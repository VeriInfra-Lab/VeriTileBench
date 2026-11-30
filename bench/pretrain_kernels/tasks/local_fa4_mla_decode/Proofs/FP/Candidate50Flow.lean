import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50Dot

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrix50 (s : State Word) (g : Nat) : Values Word .real [1,lanes] :=
  fun i => (s.mem "candidate_vto_copy_17" (addressLeft50 g i)).read .real

def keyMatrix50 (s : State Word) (g : Nat) : Values Word .real [lanes,cols] :=
  fun i => (s.mem "candidate_vto_copy_18" (addressRight50 g i)).read .real

structure DotStep50 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyCandidate50 cols lanes)
    (s.setReg "r50_group" .nat [] (fun _=>g)) t
  axes : AxesCandidate50 cols lanes t
  output : ∀ i : TileIndex [1,cols], t.mem "candidate_vbmm_7" (dotAddress50 g i) =
    dotCell50 rest (queryMatrix50 (lanes:=lanes) s g) (keyMatrix50 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "candidate_vbmm_7" ∨ i < g*256 ∨ (g+1)*256 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDot50 in
theorem candidate_dot_step50 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate50 cols lanes s) (colsFit : cols ≤ 256)
    (groupFit : g < 8) (qBound : 4096 ≤ b "candidate_vto_copy_17") (kBound : 131072 ≤ b "candidate_vto_copy_18")
    (out : 2048 ≤ b "candidate_vbmm_7") : ∃ t, DotStep50 rest b cols lanes g s t := by
  let initial := s.setReg "r50_group" .nat [] (fun _=>g)
  have a0 : AxesCandidate50 cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupCandidate50 g initial := by simp [initial,GroupCandidate50,State.setReg]
  let first := loadLeft50 cols lanes initial g
  have tr0 : Trace (model rest) b (leftCandidate50 cols lanes) initial first :=
    traceLeft50 rest cols lanes initial g a0 g0 b qBound
  have a1 : AxesCandidate50 cols lanes first := by
    constructor <;> simp [first,loadLeft50,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupCandidate50 g first := by
    change first.regs .nat [] "r50_group"=some (fun _=>g)
    simpa [first,loadLeft50,State.setReg] using g0
  let both := loadRight50 cols lanes first g
  have tr1 : Trace (model rest) b (rightCandidate50 cols lanes) first both :=
    traceRight50 rest cols lanes first g a1 g1 b kBound
  have a2 : AxesCandidate50 cols lanes both := by
    constructor <;> simp [both,loadRight50,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupCandidate50 g both := by
    change both.regs .nat [] "r50_group"=some (fun _=>g)
    simpa [both,loadRight50,State.setReg] using g1
  let left : Values Word .real [1,lanes] := queryMatrix50 s g
  let right : Values Word .real [lanes,cols] := keyMatrix50 s g
  have leftReady : both.regs .real [1,lanes] "r50_left" = some left := by
    simp [both,first,loadRight50,loadLeft50,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .real [lanes,cols] "r50_right" = some right := by
    simp [both,first,loadRight50,loadLeft50,initial,State.setReg,right]
    rfl
  let t := runDot50 rest cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotCandidate50 cols lanes) both t.val :=
    ⟨t.property,safeDot50 rest cols lanes both g a2 g2 left right leftReady rightReady b colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axes50 rest cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsCandidate50]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_at50 rest cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "candidate_vbmm_7" ∨ ∀ j : TileIndex [1,cols],
        j ∈ TileShape.allIndices [1,cols] → i ≠ dotAddress50 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddress50 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddress50 at equal
        omega
    exact dot_frame50 rest cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean candidate_dot_step50
end
end VeriTile.Triton.FP.FA4MLA.Decode
