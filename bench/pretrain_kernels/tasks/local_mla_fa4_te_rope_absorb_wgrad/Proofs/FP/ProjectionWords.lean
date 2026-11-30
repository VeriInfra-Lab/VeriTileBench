import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjectionSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjectionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ProjectionWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding arithmetic bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsOriginal28)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared write_frame keep)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_wgrad.ReferencePrepared (configured operandModel backend_agreement)
open local_mla_fa4_absorb_wgrad.ReferenceProjectionSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 13000000

private theorem projection_layout :
    slice donorBody 89 57 ++ (slice donorBody 146 8 ++
      (slice donorBody 154 41 ++ slice donorBody 195 8)) = slice donorBody 89 114 := rfl

theorem execute (rest : Algebra Word) (s : State Word) (packed : Prepared "" s) :
    ∃ t, Trace (model (operandModel rest)) former (slice donorBody 89 114) s t ∧ local_mla_fa4_absorb_wgrad.ReferenceProjection.Heads t := by
  let M := operandModel rest
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryOriginal.execute (configured rest) s
    packed.tokens packed.queryWeight packed.queryGain packed.queryHeads
  have keyProjection : MemoryAs s "vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsOriginal28 M former q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("vmm_2",147456)] q k := write_frame keySaved
  have projected := queryFrame.append keyFrame
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.original (configured rest) k latent
    (keep projected (by decide) packed.keyGain)
  obtain ⟨t, final, saved, values⟩ := KeyOutput.executeWordsOriginal37 M former n norm
    (keep (projected.append normFrame) (by decide) packed.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have finalFrame : Frames [("vmm_3",524288)] n t := write_frame saved
  have retained := normFrame.append finalFrame
  exact ⟨t, pin (queryRun.concat (keyRun.concat (normRun.concat final))) projection_layout,
    ⟨keep (keyFrame.append retained) (by decide) query, keep retained (by decide) latent, values⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ProjectionWords
