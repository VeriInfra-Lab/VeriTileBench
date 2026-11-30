import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section

def signedRemainder (x divisor : Int) : Int :=
  x - (if x<0 then -(divisor*((-x)/divisor)) else divisor*(x/divisor))

theorem remainder_256 (x : Int) : signedRemainder x 256<256 := by
  unfold signedRemainder
  split <;> omega

theorem remainder_128 (x : Int) : signedRemainder x 128<128 := by
  unfold signedRemainder
  split <;> omega

def weightGatherAddress (s : State Word) (i : Nat) : Nat :=
  let x := (s.mem "candidate_vsort_index" i).read .int
  (signedRemainder (signedRemainder x 256) 256*128 +
    signedRemainder (signedRemainder (x/256) 128) 128).toNat

theorem weightGatherAddress_bound (s : State Word) (i : Nat) : weightGatherAddress s i<32768 := by
  let x := (s.mem "candidate_vsort_index" i).read .int
  have a := remainder_256 (signedRemainder x 256)
  have b := remainder_128 (signedRemainder (x/256) 128)
  change (signedRemainder (signedRemainder x 256) 256*128 +
    signedRemainder (signedRemainder (x/256) 128) 128).toNat<32768
  omega

def tokenGatherAddress (s : State Word) (i : Nat) : Nat :=
  let x := (s.mem "candidate_vremainder" ((i/2048)%1536)).read .int
  (signedRemainder x 256*2048 + Int.ofNat (i%2048)).toNat

theorem tokenGatherAddress_bound (s : State Word) (i : Nat) : tokenGatherAddress s i<524288 := by
  let x := (s.mem "candidate_vremainder" ((i/2048)%1536)).read .int
  have a := remainder_256 x
  have b : Int.ofNat (i%2048)<2048 := Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))
  change (signedRemainder x 256*2048 + Int.ofNat (i%2048)).toNat<524288
  omega

def address (rows stride i : Nat) : Nat := (i/stride)%rows*stride+i%stride

theorem address_bound (rows stride i : Nat) (hRows : 0<rows) (hStride : 0<stride) :
    address rows stride i<rows*stride := by
  have row := Nat.mod_lt (i/stride) hRows
  have col := Nat.mod_lt i hStride
  have upper := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt row)
  rw [Nat.succ_mul] at upper
  unfold address
  omega

#axiomsClean weightGatherAddress_bound
#axiomsClean tokenGatherAddress_bound
#axiomsClean address_bound
end
end VeriTile.Triton.FP.PermuteProbabilityPair
