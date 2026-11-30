import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Source
    import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
    import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Data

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

open VeriTile.Triton.FP.FusedPermutePair (zeroWords reduce_zero)

    theorem zeroProducts :
        FP.mul .ieeeValue zero32 zero32=zero32 ∧ FP.mul .ieeeValue zero32 widenedWeight=zero32 := by
      decide +kernel

    theorem multiply_zero (rest : Algebra Word) (p : Option ComputeDType)
        (w : Word) (known : WidenedWeight w) :
        (model rest).binary p .real .mul (store32 zero32) w=store32 zero32 := by
      rcases known with rfl|rfl
      · simp [model,store32,zeroProducts.1]
      · simp [model,store32,zeroProducts.2]

    #axiomsClean multiply_zero
    end
end VeriTile.Triton.FP.FusedUnpermutePair
