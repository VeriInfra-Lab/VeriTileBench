import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermuteProbabilityPair (signedRemainder)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices TileShape.boolCount32


def originalGatherIndex (s : State Word) (i : Nat) : Nat :=
  let token := (s.mem "vsum_4" (i/2048%1856)).read .int
  (signedRemainder token 256*2048 + (Int.ofNat i)%2048).toNat

theorem originalGatherIndex_bound (s : State Word) (i : Nat) : originalGatherIndex s i < 524288 := by
  have rem (x : Int) : signedRemainder x 256<256 := by
    unfold signedRemainder
    split <;> omega
  have low : (Int.ofNat i)%2048<2048 := Int.emod_lt_of_pos _ (by decide)
  unfold originalGatherIndex
  dsimp
  specialize rem ((s.mem "vsum_4" (i/2048%1856)).read .int)
  omega

#axiomsClean originalGatherIndex_bound
end
end VeriTile.Triton.FP.FusedPermutePaddedPair
