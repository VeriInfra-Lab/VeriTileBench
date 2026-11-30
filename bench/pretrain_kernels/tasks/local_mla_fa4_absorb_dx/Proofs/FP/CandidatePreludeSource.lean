import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePreludeSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6500000

private theorem layout : slice 0 32 ++ (slice 32 32 ++ (slice 64 32 ++ (slice 96 32 ++ (slice 128 32 ++ (slice 160 32 ++ (slice 192 32 ++ (slice 224 32))))))) = body.take 256 := rfl

private theorem source : body.take 256 = Kernels.candidate.surfaceBody.take 256 := rfl

private theorem bounded (M : Algebra Word) : Transfers M former limits (body.take 256) :=
  layout ▸ (append (block1 M) (append (block2 M) (append (block3 M) (append (block4 M) (append (block5 M) (append (block6 M) (append (block7 M) ((block8 M)))))))))

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (body.take 256) s t) :
    Trace M limits (Kernels.candidate.surfaceBody.take 256) s t :=
  pin ⟨ran.ran, trace M former limits (body.take 256) (bounded M) s ran.safe⟩ source

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePreludeSource
