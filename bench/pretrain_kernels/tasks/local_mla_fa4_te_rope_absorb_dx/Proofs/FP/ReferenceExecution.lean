import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.RotaryAdjointReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyPathReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.RotaryAdjointSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.RotaryAdjointSource.Rotate
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.RotaryAdjointSource.QueryAndStore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyPathSource.ProjectNormalize

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (referenceSeed referenceDonor reference_donor)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate rest)
abbrev backend := local_mla_fa4_te_rope_nonabsorb_dx.AbsorbedReplay.backend
private abbrev body := Kernels.original.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem observed {names : Renaming} (s : State Word) (src dst : RegionName)
    (port : names.regions src = dst) : (relabel names.symm s).mem src 0 = s.mem dst 0 := by
  change s.mem (names.regions src) 0 = s.mem dst 0
  rw [port]

private theorem rotate (rest : Algebra Word) (s : State Word) (prob : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) caps ((body.drop 382).take 170) s t ∧ t.mem "vcat_6" 0 = nan := by
  open RotaryAdjointSource in
    obtain ⟨t, trace, word⟩ := local_mla_fa4_te_rope_nonabsorb_dx.AbsorbedReplay.throughRotary rest (relabel names.symm s)
      ((observed (names := names) s "vsoftmax" "vsoftmax" (by decide +kernel)).trans prob)
    have old : slice donorBody 382 54 ++ slice donorBody 436 116 = slice donorBody 382 170 := rfl
    have actual : slice targetBody 382 54 ++ slice targetBody 436 116 = slice targetBody 382 170 := rfl
    have run := transfer (backend rest) (slice donorBody 382 170) (slice targetBody 382 170) s t
      (old ▸ actual ▸ join Attention.correspondence Rotate.correspondence)
      (old ▸ FP.AbsorbCandidateBounds.append (Attention.bounded _) (Rotate.bounded _)) trace
    have port : names.regions.symm "vcat_6" = "vcat_6" := by decide +kernel
    exact ⟨_, run, (port ▸ relabel_mem names t "vcat_6" 0).trans word⟩

private theorem key (rest : Algebra Word) (s : State Word) (input : s.mem "vcat_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((body.drop 552).take 92) s t ∧ t.mem "vmm_7" 0 = nan := by
  let names := KeyPathSource.names
  obtain ⟨t, block, word⟩ := local_mla_fa4_absorb_dx.AbsorbedKeyReplay.execute (referenceDonor (configured rest))
    (relabel names.symm s) ((observed (names := names) s "vcat_4" "vcat_6" (by decide +kernel)).trans input)
  rw [reference_donor (configured rest)] at block
  have run := KeyPathSource.ProjectNormalize.transport (backend rest) s t block
  have port : names.regions.symm "vmm_7" = "vmm_7" := by decide +kernel
  exact ⟨_, run, (port ▸ relabel_mem names t "vmm_7" 0).trans word⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) caps body (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, first, prob⟩ := ReferenceScores.execute (withSincos (referenceSeed (configured rest))) job
  have front : Trace (backend rest) caps (body.take 382) _ a := first
  obtain ⟨b, middle, gradient⟩ := rotate rest a prob
  obtain ⟨c, projected, keyWord⟩ := key rest b gradient
  let names := RotaryAdjointSource.names
  obtain ⟨t, donor, word⟩ := local_mla_fa4_te_rope_nonabsorb_dx.AbsorbedReplay.finish rest (relabel names.symm c)
    ((observed (names := names) c "vmm_7" "vmm_7" (by decide +kernel)).trans keyWord)
  have finalRun := RotaryAdjointSource.QueryAndStore.transport (backend rest) c t donor
  have port : names.regions.symm "out" = "out" := by decide +kernel
  exact ⟨_, pin (front.concat (middle.concat (projected.concat finalRun))) (by rfl),
    (port ▸ relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.ReferenceExecution
