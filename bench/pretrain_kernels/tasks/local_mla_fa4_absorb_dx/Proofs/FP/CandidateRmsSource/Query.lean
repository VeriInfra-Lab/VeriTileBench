import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRmsSource.Bounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource.Query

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

private theorem block903 (M : Algebra Word) :
    Transfers M former limits (slice donor 903 18) := by
  prove_bound_transfer capacity

private theorem block921 (M : Algebra Word) :
    Transfers M former limits (slice donor 921 18) := by
  prove_bound_transfer capacity

private theorem block939 (M : Algebra Word) :
    Transfers M former limits (slice donor 939 18) := by
  prove_bound_transfer capacity

private theorem block957 (M : Algebra Word) :
    Transfers M former limits (slice donor 957 18) := by
  prove_bound_transfer capacity

private theorem block975 (M : Algebra Word) :
    Transfers M former limits (slice donor 975 7) := by
  prove_bound_transfer capacity

private theorem pieces :
    slice donor 903 18 ++ (slice donor 921 18 ++ (slice donor 939 18 ++ (slice donor 957 18 ++ (slice donor 975 7)))) =
      slice donor 903 79 := rfl

private theorem exactSource : slice donor 903 79 = slice body 903 79 := rfl

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 903 79) s t) : Trace M limits (slice body 903 79) s t :=
  pin ⟨ran.ran, trace M former limits _ (pieces ▸ (append (block903 M) (append (block921 M) (append (block939 M) (append (block957 M) ((block975 M))))))) s ran.safe⟩ exactSource

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource.Query
