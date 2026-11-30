import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.FusedPermutePair (clampIndex clampIndex_bound)

def scatterIndex (s : State Word) (i : Nat) : Nat :=
  let x := (s.mem "candidate_vclamp_min" (clampIndex i)).read .int
  (signedRemainder x 2177*2048 + (Int.ofNat i)%2048).toNat

theorem scatterIndex_bound (s : State Word) (i : Nat) : scatterIndex s i<4458496 := by
  have h (x : Int) : signedRemainder x 2177<2177 := by
    unfold signedRemainder
    split <;> omega
  have m : ((Int.ofNat i)%2048)<2048 := Int.emod_lt_of_pos _ (by decide)
  unfold scatterIndex
  dsimp
  specialize h ((s.mem "candidate_vclamp_min" (clampIndex i)).read .int)
  omega

#axiomsClean scatterIndex_bound
end
end VeriTile.Triton.FP.FusedUnpermutePair
