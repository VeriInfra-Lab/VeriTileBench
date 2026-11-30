import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceDerivative
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.HeadJoinReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.KeyHeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.KeyNormalizationReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.QueryFinishReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceMiddleSourceRotaryJoin.RotaryJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceProjectionSourceProjection.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceKeySourceNormalizeKey.NormalizeKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceMiddleSourceQueryFinish.QueryFinish

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_nonabsorb_wgrad
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 13200000

private abbrev body := Kernels.original.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)
abbrev backend (rest : Algebra Word) := arithmetic (withBf16Add rest)

private theorem heads (rest : Algebra Word) (s : State Word)
    (known : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((body.drop 383).take 120) s t ∧ t.mem "vcat_5" 0 = nan := by
  let names := ReferenceMiddleSourceRotaryJoin.names
  have seed : (relabel names.symm s).mem "vbmm_4" 0 = nan := by
    change s.mem (names.regions "vbmm_4") 0 = nan
    rw [show names.regions "vbmm_4" = "vbmm_4" by decide +kernel]
    exact known
  obtain ⟨t, runDonor, word⟩ := local_mla_fa4_hd256_nonabsorb_dx.HeadJoinReplay.execute (withBf16Add rest) (relabel names.symm s) seed
  have actual := ReferenceMiddleSourceRotaryJoin.RotaryJoin.transport (backend rest) s t runDonor
  have port : names.regions "vcat_4" = "vcat_5" := by decide +kernel
  exact ⟨_, actual, (port ▸ relabel_mem names t "vcat_4" 0).trans word⟩

private theorem project (rest : Algebra Word) (s : State Word)
    (known : s.mem "vcat_5" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((body.drop 503).take 8) s t ∧ t.mem "vmm_6" 0 = nan := by
  let names := ReferenceProjectionSourceProjection.names
  have seed : (relabel names.symm s).mem "vcat_4" 0 = nan := by
    change s.mem (names.regions "vcat_4") 0 = nan
    rw [show names.regions "vcat_4" = "vcat_5" by decide +kernel]
    exact known
  obtain ⟨t, runDonor, word⟩ := local_mla_fa4_hd256_nonabsorb_dx.KeyHeadProjection.execute (withBf16Add rest) (relabel names.symm s) seed
  have actual := ReferenceProjectionSourceProjection.Projection.transport (backend rest) s t runDonor
  have port : names.regions.symm "vmm_6" = "vmm_6" := by decide +kernel
  exact ⟨_, actual, (port ▸ relabel_mem names t "vmm_6" 0).trans word⟩

private theorem normalize (rest : Algebra Word) (s : State Word)
    (known : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((body.drop 511).take 84) s t ∧ t.mem "vmm_7" 0 = nan := by
  let names := ReferenceKeySourceNormalizeKey.names
  have seed : (relabel names.symm s).mem "vmm_6" 0 = nan := by
    change s.mem (names.regions "vmm_6") 0 = nan
    rw [show names.regions "vmm_6" = "vmm_6" by decide +kernel]
    exact known
  obtain ⟨t, runDonor, word⟩ := local_mla_fa4_hd256_nonabsorb_dx.KeyNormalizationReplay.execute (withBf16Add rest) (relabel names.symm s) seed
  have actual := ReferenceKeySourceNormalizeKey.NormalizeKey.transport (backend rest) s t runDonor
  have port : names.regions.symm "vmm_7" = "vmm_7" := by decide +kernel
  exact ⟨_, actual, (port ▸ relabel_mem names t "vmm_7" 0).trans word⟩

private theorem finish (rest : Algebra Word) (s : State Word)
    (known : s.mem "vmm_7" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((body.drop 595).take 96) s t ∧ t.mem "out" 0 = nan := by
  let names := ReferenceMiddleSourceQueryFinish.names
  have seed : (relabel names.symm s).mem "vmm_7" 0 = nan := by
    change s.mem (names.regions "vmm_7") 0 = nan
    rw [show names.regions "vmm_7" = "vmm_7" by decide +kernel]
    exact known
  obtain ⟨t, runDonor, word⟩ := local_mla_fa4_hd256_nonabsorb_dx.QueryFinishReplay.execute rest (relabel names.symm s) seed
  have actual := ReferenceMiddleSourceQueryFinish.QueryFinish.transport (backend rest) s t runDonor
  have port : names.regions.symm "out" = "out" := by decide +kernel
  exact ⟨_, actual, (port ▸ relabel_mem names t "out" 0).trans word⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) caps body (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, normalized, da⟩ := ReferenceDerivative.execute (withBf16Add rest) job
  obtain ⟨b, joined, db⟩ := heads rest a da
  obtain ⟨c, projected, dc⟩ := project rest b db
  obtain ⟨k, gradient, dk⟩ := normalize rest c dc
  obtain ⟨t, written, observed⟩ := finish rest k dk
  exact ⟨t, pin (normalized.concat (joined.concat (projected.concat (gradient.concat written)))) (by rfl),
    observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceExecution
