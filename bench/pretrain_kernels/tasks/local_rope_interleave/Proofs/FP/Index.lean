import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.HalfAddresses
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage8
namespace VeriTile.Triton.FP.RopeLayout.Interleave

def parity (odd : Bool) : Nat := if odd then 1 else 0

def lane (i : HalfCoordinate) (odd : Bool) : Coordinate :=
  (i.1,i.2.1,i.2.2.1,⟨2*i.2.2.2.val+parity odd,by
    have := i.2.2.2.isLt
    cases odd <;> simp [parity] <;> omega⟩)

def outputLane (i : HalfCoordinate) (high : Bool) : Coordinate :=
  if high then upperHalf i else lowerHalf i

def canonicalLane (i : Coordinate) : HalfCoordinate × Bool :=
  (halfWidth i,decide (64 ≤ i.2.2.2.val))

theorem outputLane_index (i : Coordinate) :
    outputLane (canonicalLane i).1 (canonicalLane i).2 = i := by
  rcases i with ⟨b,h,p,d⟩
  have := d.isLt
  by_cases hi : 64≤d.val
  · simp [outputLane,canonicalLane,hi,upperHalf,halfWidth]
    apply Fin.ext
    dsimp
    omega
  · simp [outputLane,canonicalLane,hi,lowerHalf,halfWidth]
    apply Fin.ext
    dsimp
    omega

theorem phase_of_lane (i : HalfCoordinate) (odd : Bool) :
    phaseIndex (lane i odd)=newPhaseAddr i.2.2.1 i.2.2.2 odd := by
  unfold phaseIndex lane newPhaseAddr parity
  simp only
  omega

theorem column_of_outputLane (i : HalfCoordinate) (high : Bool) :
    (outputLane i high).2.2.2.val=i.2.2.2.val+(if high then 64 else 0) := by
  cases high <;> simp [outputLane,lowerHalf,upperHalf]

theorem phase_of_outputLane (i : HalfCoordinate) (high : Bool) :
    phaseIndex (outputLane i high)=oldPhaseAddr i.2.2.1 i.2.2.2 high := by
  cases high <;> simp [outputLane,phaseIndex,oldPhaseAddr,lowerHalf,upperHalf,Nat.add_assoc]

theorem half_of_outputLane (i : HalfCoordinate) (high : Bool) :
    halfWidth (outputLane i high) = i := by
  rcases i with ⟨b,h,p,d⟩
  have range := d.isLt
  cases high
  · simp [outputLane,halfWidth,lowerHalf,Nat.mod_eq_of_lt range]
  · have wrap : (d.val + 64) % 64 = d.val := by omega
    simp [outputLane,halfWidth,upperHalf,wrap]

theorem half_of_lane (i : HalfCoordinate) (odd : Bool) :
    let z := (lane i odd).2.2.2.val
    z/2%64=i.2.2.2.val ∧ z%2=parity odd := by
  have := i.2.2.2.isLt
  cases odd <;> simp [lane,parity] <;> omega

theorem input_interleave_even (i : HalfCoordinate) :
    inputLayout (lane i Bool.false) = i.1.val*262144+i.2.1.val*16384+i.2.2.1.val*128+i.2.2.2.val*2 := by
  simp [inputLayout,lane,parity,Nat.mul_comm]

theorem input_interleave_odd (i : HalfCoordinate) :
    inputLayout (lane i Bool.true) = i.1.val*262144+i.2.1.val*16384+i.2.2.1.val*128+i.2.2.2.val*2+1 := by
  simp [inputLayout,lane,parity,Nat.add_assoc,Nat.mul_comm]

def permutation (d : Nat) : Nat := 2*(d%64)+(d/64)%2

theorem permutation_bound (d : Nat) : permutation d<128 := by
  unfold permutation
  omega

theorem permutation_spec (d : Nat) (inside : d<128) :
    permutation d=(if d<64 then d*2 else 1+(d-64)*2) := by
  unfold permutation
  split <;> omega

theorem permuted_output_lane (i : HalfCoordinate) (high : Bool) :
    permutation (outputLane i high).2.2.2.val=(lane i high).2.2.2.val := by
  have := i.2.2.2.isLt
  rw [column_of_outputLane]
  cases high <;> simp [lane,parity,permutation] <;> omega

#axiomsClean outputLane_index
#axiomsClean phase_of_lane
#axiomsClean phase_of_outputLane
#axiomsClean half_of_outputLane
#axiomsClean half_of_lane
#axiomsClean permuted_output_lane

end VeriTile.Triton.FP.RopeLayout.Interleave
