import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate20LeftAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate20RightAddress
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate20Dot

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

def queryMatrix20 (s : State Word) (g : Nat) : Values Word .real [1,lanes] :=
  fun i => (s.mem "candidate_vto_copy_7" (addressLeft20 g i)).read .real

def keyMatrix20 (s : State Word) (g : Nat) : Values Word .real [lanes,cols] :=
  fun i => (s.mem "candidate_vto_copy_8" (addressRight20 g i)).read .real

structure DotStep20 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat)
    (g : Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b (bodyCandidate20 cols lanes)
    (s.setReg "r20_group" .nat [] (fun _=>g)) t
  axes : AxesCandidate20 cols lanes t
  output : ∀ i : TileIndex [1,cols], t.mem "candidate_vbmm_3" (dotAddress20 g i) =
    dotCell20 rest (queryMatrix20 (lanes:=lanes) s g) (keyMatrix20 s g) i
  frame : ∀ (r : RegionName) i, r ≠ "candidate_vbmm_3" ∨ i < g*256 ∨ (g+1)*256 ≤ i → t.mem r i=s.mem r i

attribute [local irreducible] runDot20 in
theorem candidate_dot_step20 (rest : Algebra Word) (b : RegionName→Nat) (cols lanes : Nat) (s : State Word)
    (g : Nat) (axes : AxesCandidate20 cols lanes s) (colsFit : cols ≤ 256)
    (groupFit : g < 8) (qBound : 4096 ≤ b "candidate_vto_copy_7") (kBound : 131072 ≤ b "candidate_vto_copy_8")
    (out : 2048 ≤ b "candidate_vbmm_3") : ∃ t, DotStep20 rest b cols lanes g s t := by
  let initial := s.setReg "r20_group" .nat [] (fun _=>g)
  have a0 : AxesCandidate20 cols lanes initial := by
    constructor <;> simp [initial,State.setReg,axes.row,axes.col,axes.reduction]
  have g0 : GroupCandidate20 g initial := by simp [initial,GroupCandidate20,State.setReg]
  let first := loadLeft20 cols lanes initial g
  have tr0 : Trace (model rest) b (leftCandidate20 cols lanes) initial first :=
    traceLeft20 rest cols lanes initial g a0 g0 b qBound
  have a1 : AxesCandidate20 cols lanes first := by
    constructor <;> simp [first,loadLeft20,State.setReg,a0.row,a0.col,a0.reduction]
  have g1 : GroupCandidate20 g first := by
    change first.regs .nat [] "r20_group"=some (fun _=>g)
    simpa [first,loadLeft20,State.setReg] using g0
  let both := loadRight20 cols lanes first g
  have tr1 : Trace (model rest) b (rightCandidate20 cols lanes) first both :=
    traceRight20 rest cols lanes first g a1 g1 b kBound
  have a2 : AxesCandidate20 cols lanes both := by
    constructor <;> simp [both,loadRight20,State.setReg,a1.row,a1.col,a1.reduction]
  have g2 : GroupCandidate20 g both := by
    change both.regs .nat [] "r20_group"=some (fun _=>g)
    simpa [both,loadRight20,State.setReg] using g1
  let left : Values Word .real [1,lanes] := queryMatrix20 s g
  let right : Values Word .real [lanes,cols] := keyMatrix20 s g
  have leftReady : both.regs .real [1,lanes] "r20_left" = some left := by
    simp [both,first,loadRight20,loadLeft20,initial,State.setReg,left]
    rfl
  have rightReady : both.regs .real [lanes,cols] "r20_right" = some right := by
    simp [both,first,loadRight20,loadLeft20,initial,State.setReg,right]
    rfl
  let t := runDot20 rest cols lanes both g a2 g2 left right leftReady rightReady
  have tr2 : Trace (model rest) b (dotCandidate20 cols lanes) both t.val :=
    ⟨t.property,safeDot20 rest cols lanes both g a2 g2 left right leftReady rightReady b colsFit groupFit out⟩
  refine ⟨t.val,?_,dot_axes20 rest cols lanes both g a2 g2 left right leftReady rightReady,?_,?_⟩
  · rw [partsCandidate20]
    exact tr0.concat (tr1.concat tr2)
  · intro i
    exact dot_at20 rest cols lanes both g a2 g2 left right leftReady rightReady colsFit i
  · intro r i exterior
    have outside : r ≠ "candidate_vbmm_3" ∨ ∀ j : TileIndex [1,cols],
        j ∈ TileShape.allIndices [1,cols] → i ≠ dotAddress20 g j := by
      rcases exterior with other|lower|higher
      · exact Or.inl other
      · right
        intro j _ equal
        unfold dotAddress20 at equal
        omega
      · right
        intro j _ equal
        have hr := j.1.isLt
        have hc := j.2.1.isLt
        unfold dotAddress20 at equal
        omega
    exact dot_frame20 rest cols lanes both g a2 g2 left right leftReady rightReady r i outside

#axiomsClean candidate_dot_step20
end
end VeriTile.Triton.FP.FA4MLA.Decode
