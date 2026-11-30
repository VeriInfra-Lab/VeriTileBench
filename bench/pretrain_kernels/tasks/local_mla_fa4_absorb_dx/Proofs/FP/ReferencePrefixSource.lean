import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part9
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part10
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part11
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part12
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part13
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part14
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part15
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part16
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part17
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part18
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefixSource.Part19
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefixSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6500000

private theorem layout : slice 0 17 ++ (slice 17 17 ++ (slice 34 17 ++ (slice 51 17 ++ (slice 68 17 ++ (slice 85 17 ++ (slice 102 17 ++ (slice 119 17 ++ (slice 136 17 ++ (slice 153 17 ++ (slice 170 17 ++ (slice 187 17 ++ (slice 204 17 ++ (slice 221 17 ++ (slice 238 17 ++ (slice 255 17 ++ (slice 272 17 ++ (slice 289 17 ++ (slice 306 12)))))))))))))))))) = body.take 318 := rfl

private theorem source : body.take 318 = Kernels.original.surfaceBody.take 318 := rfl

private theorem bounded (M : Algebra Word) : Transfers M former limits (body.take 318) :=
  layout ▸ (append (block1 M) (append (block2 M) (append (block3 M) (append (block4 M) (append (block5 M) (append (block6 M) (append (block7 M) (append (block8 M) (append (block9 M) (append (block10 M) (append (block11 M) (append (block12 M) (append (block13 M) (append (block14 M) (append (block15 M) (append (block16 M) (append (block17 M) (append (block18 M) ((block19 M))))))))))))))))))))

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (body.take 318) s t) :
    Trace M limits (Kernels.original.surfaceBody.take 318) s t :=
  pin ⟨ran.ran, trace M former limits (body.take 318) (bounded M) s ran.safe⟩ source

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefixSource
