import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ProjectionPrelude (Inputs bounds bind_trace keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

private theorem source :
    Kernels.original.surfaceBody.take 203 ++ (((Kernels.original.surfaceBody.drop 203).take 35) ++
      (((Kernels.original.surfaceBody.drop 238).take 35) ++ Kernels.original.surfaceBody.drop 273)) =
        Kernels.original.surfaceBody := rfl

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨p, prepared, data⟩ := OriginalProjection.execute rest s incoming
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.original rest p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.original rest q
    (keep queryFrame (by decide) data.latent)
  let fixed := queryFrame.append keyFrame
  obtain ⟨t, ran, output⟩ := OriginalTail.execute (withKeyWidth rest) bounds WitnessInput.original_tail_fits k
    (keep keyFrame (by decide) query) key
    (keep fixed (by decide) data.mask) (keep fixed (by decide) data.query)
    (keep fixed (by decide) data.keyValue) (keep fixed (by decide) data.outputWeight)
  exact ⟨t, bind_trace (prepared.concat (queryRun.concat (keyRun.concat ran))) source, output⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalExecution
