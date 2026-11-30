import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47Dot

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrix47 (s : State Word) (g : Nat) : Values Word .real [1,lanes] :=
  fun i => (s.mem "candidate_vto_copy_15" (addressLeft47 g i)).read .real

def keyMatrix47 (s : State Word) (g : Nat) : Values Word .real [lanes,cols] :=
  fun i => (s.mem "candidate_vto_copy_16" (addressRight47 g i)).read .real

structure DotStep47 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyCandidate47 cols lanes)
    (s.setReg "r47_group" .nat [] (fun _=>g)) t
  axes : AxesCandidate47 cols lanes t
  output : ∀ i : TileIndex [1,cols], t.mem "candidate_vbmm_6" (dotAddress47 g i) =
    dotCell47 rest (queryMatrix47 (lanes:=lanes) s g) (keyMatrix47 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "candidate_vbmm_6" ∨ i < g*256 ∨ (g+1)*256 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDot47 in
theorem candidate_dot_step47 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate47 cols lanes s) (colsFit : cols ≤ 256)
    (groupFit : g < 8) (qBound : 512 ≤ b "candidate_vto_copy_15") (kBound : 16384 ≤ b "candidate_vto_copy_16")
    (out : 2048 ≤ b "candidate_vbmm_6") : ∃ t, DotStep47 rest b cols lanes g s t := by
  let initial := s.setReg "r47_group" .nat [] (fun _=>g)
  have a0 : AxesCandidate47 cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupCandidate47 g initial := by simp [initial,GroupCandidate47,State.setReg]
  let first := loadLeft47 cols lanes initial g
  have tr0 : Trace (model rest) b (leftCandidate47 cols lanes) initial first :=
    traceLeft47 rest cols lanes initial g a0 g0 b qBound
  have a1 : AxesCandidate47 cols lanes first := by
    constructor <;> simp [first,loadLeft47,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupCandidate47 g first := by
    change first.regs .nat [] "r47_group"=some (fun _=>g)
    simpa [first,loadLeft47,State.setReg] using g0
  let both := loadRight47 cols lanes first g
  have tr1 : Trace (model rest) b (rightCandidate47 cols lanes) first both :=
    traceRight47 rest cols lanes first g a1 g1 b kBound
  have a2 : AxesCandidate47 cols lanes both := by
    constructor <;> simp [both,loadRight47,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupCandidate47 g both := by
    change both.regs .nat [] "r47_group"=some (fun _=>g)
    simpa [both,loadRight47,State.setReg] using g1
  let left : Values Word .real [1,lanes] := queryMatrix47 s g
  let right : Values Word .real [lanes,cols] := keyMatrix47 s g
  have leftReady : both.regs .real [1,lanes] "r47_left" = some left := by
    simp [both,first,loadRight47,loadLeft47,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .real [lanes,cols] "r47_right" = some right := by
    simp [both,first,loadRight47,loadLeft47,initial,State.setReg,right]
    rfl
  let t := runDot47 rest cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotCandidate47 cols lanes) both t.val :=
    ⟨t.property,safeDot47 rest cols lanes both g a2 g2 left right leftReady rightReady b colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axes47 rest cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsCandidate47]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_at47 rest cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "candidate_vbmm_6" ∨ ∀ j : TileIndex [1,cols],
        j ∈ TileShape.allIndices [1,cols] → i ≠ dotAddress47 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddress47 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddress47 at equal
        omega
    exact dot_frame47 rest cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean candidate_dot_step47
end
end VeriTile.Triton.FP.FA4MLA.Decode
