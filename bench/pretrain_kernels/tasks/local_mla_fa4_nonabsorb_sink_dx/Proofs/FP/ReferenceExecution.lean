import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceDerivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceBridgeSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceWrite
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_nonabsorb_dx.ReferenceTail (backend arithmeticState derivativeModel derivative_backend)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000
attribute [local irreducible] relabel

private abbrev body := Kernels.original.surfaceBody
private abbrev nan := bf (FP.Value.qNaN .bf16)

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds body s t ∧ t.mem "out" 0 = nan := by
  let model := derivativeModel rest
  obtain ⟨a, ra, probabilities⟩ := ReferencePrefix.execute (withBf16Sums (withKeyWidth model)) s input
  rw [normalization_backend] at ra
  change Trace (local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities.arithmetic model) _ _ _ _ at ra
  rw [derivative_backend rest] at ra
  obtain ⟨b, rb, key⟩ := ReferenceDerivative.execute model a (probabilities 0 (by decide))
  rw [derivative_backend rest] at rb
  let names := ReferenceBridgeSource.names
  obtain ⟨c, bridge⟩ := local_mla_fa4_nonabsorb_dx.ReferenceBridge.execute
    (arithmeticState rest) (relabel names.symm b) (local_mla_fa4_nonabsorb_dx.ReferenceTail.sum_supported rest)
  let d := relabel names c
  have rc := ReferenceBridgeSource.Block.transport (backend rest) b c bridge
  have known : d.mem "vbmm_4" 0 = nan :=
    (preserved (backend rest) "vbmm_4" 0 _ (by decide +kernel) b d rc.ran).trans key
  obtain ⟨e, re, joined⟩ := ReferenceJoin.execute rest d known
  obtain ⟨t, rt, word⟩ := ReferenceWrite.execute rest e joined
  have tail := next 333 50 75 rb rc
  have tail := next 333 125 45 tail re
  have tail := next 333 170 188 tail rt
  exact ⟨t, concatenate_prefix (body := body) (offset := 333) (count := 358) ra tail, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceExecution
