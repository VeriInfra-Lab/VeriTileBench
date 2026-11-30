import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (signedRemainder)
noncomputable section

def clampIndex (i : Nat) : Nat :=
  ((((i/2048)%32768)/128)%256)*128+(i/2048)%128

theorem clampIndex_bound (i : Nat) : clampIndex i<32768 := by
  unfold clampIndex
  omega

def scatterIndex (s : State Word) (i : Nat) : Nat :=
  let x := (s.mem "candidate_vclamp_min" (clampIndex i)).read .int
  (signedRemainder x 257*2048 + (Int.ofNat i)%2048).toNat

theorem scatterIndex_bound (s : State Word) (i : Nat) : scatterIndex s i<526336 := by
  have h (x : Int) : signedRemainder x 257<257 := by
    unfold signedRemainder
    split <;> omega
  have m : ((Int.ofNat i)%2048)<2048 := Int.emod_lt_of_pos _ (by decide)
  unfold scatterIndex
  dsimp
  specialize h ((s.mem "candidate_vclamp_min" (clampIndex i)).read .int)
  omega

#axiomsClean scatterIndex_bound
end
end VeriTile.Triton.FP.FusedPermutePair
