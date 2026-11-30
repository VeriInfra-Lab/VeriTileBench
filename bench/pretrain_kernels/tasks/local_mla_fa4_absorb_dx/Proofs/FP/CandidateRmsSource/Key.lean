import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Bounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource.Key

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource (former limits donor body slice capacity)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem block811 (M : Algebra Word) :
    Transfers M former limits (slice donor 811 18) := by
  prove_bound_transfer capacity

private theorem block829 (M : Algebra Word) :
    Transfers M former limits (slice donor 829 18) := by
  prove_bound_transfer capacity

private theorem block847 (M : Algebra Word) :
    Transfers M former limits (slice donor 847 18) := by
  prove_bound_transfer capacity

private theorem block865 (M : Algebra Word) :
    Transfers M former limits (slice donor 865 18) := by
  prove_bound_transfer capacity

private theorem block883 (M : Algebra Word) :
    Transfers M former limits (slice donor 883 12) := by
  prove_bound_transfer capacity

private theorem pieces :
    slice donor 811 18 ++ (slice donor 829 18 ++ (slice donor 847 18 ++ (slice donor 865 18 ++ (slice donor 883 12)))) =
      slice donor 811 84 := rfl

private theorem exactSource : slice donor 811 84 = slice body 811 84 := rfl

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 811 84) s t) : Trace M limits (slice body 811 84) s t :=
  pin ⟨ran.ran, trace M former limits _ (pieces ▸ (append (block811 M) (append (block829 M) (append (block847 M) (append (block865 M) ((block883 M))))))) s ran.safe⟩ exactSource

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource.Key
