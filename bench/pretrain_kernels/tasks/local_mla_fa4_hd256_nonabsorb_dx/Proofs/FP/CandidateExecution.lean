import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.KeyRmsSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.InputQuerySource.Finish
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.QueryWriteReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateHeadGradients
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.InputKeyDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.PackKeyGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord one16 sixteen16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_hd256_absorb_dx
open Arithmetic (withBf16Add withBf16Negate)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 10500000

private abbrev machine := GradientModel.candidate
private abbrev base (rest : Algebra Word) := withBf16Negate (GradientModel.withLiterals rest)
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev slice (start len : Nat) := (body.drop start).take len

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) caps body (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨s, front, ready⟩ := CandidateHeadGradients.execute rest job
  let nm := KeyRmsSource.names
  obtain ⟨a0, raw, grad⟩ := NormalizationReplay.execute rest (relabel nm.symm s)
    (source_memory (names := nm) (source := "candidate_vto_copy_1") (by decide +kernel) ready.saved.keyGain)
    (source_memory (names := nm) (source := "candidate_vto_copy_16") (by decide +kernel) ready.saved.keyRaw)
    (source_memory (names := nm) (source := "candidate_vrsqrt") (by decide +kernel) ready.saved.keyInverse)
    (source_memory (names := nm) (source := "candidate_vmm_10") (by decide +kernel) ready.heads)
  let a := relabel nm a0
  have ra := KeyRmsSource.Normalize.transport (machine rest) s a0 raw
  obtain ⟨b, rb, packed⟩ := PackKeyGradient.execute rest a
    (target_memory (names := nm) (source := "candidate_vto_copy_55") (by decide +kernel) grad)
    (keep ra (by decide +kernel) ready.key)
  have throughB := ra.concat rb
  obtain ⟨c, rc, key⟩ := InputKeyDot.execute rest b packed
    (keep throughB (by decide +kernel) ready.saved.keyProjection)
  have throughC := throughB.concat rc
  let names := InputQuerySource.names
  have keyCell : (relabel names.symm c).mem "candidate_vmm_9" 0 = bf plus16 := by
    change c.mem (names.regions "candidate_vmm_9") 0 = _
    rw [show names.regions "candidate_vmm_9" = "candidate_vmm_5" by decide +kernel]
    exact key
  obtain ⟨t, donor, word⟩ := QueryWriteReplay.execute rest (relabel names.symm c) keyCell
    (source_memory (names := names) (source := "candidate_vcat_11") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.query))
    (source_memory (names := names) (source := "candidate_vto_copy_2") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryHeads))
    (source_memory (names := names) (source := "candidate_vto_copy_1") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryGain))
    (source_memory (names := names) (source := "candidate_vto_copy_16") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryRaw))
    (source_memory (names := names) (source := "candidate_vrsqrt") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryInverse))
    (source_memory (names := names) (source := "candidate_vto_copy") (by decide +kernel)
      (keep throughC (by decide +kernel) ready.saved.queryProjection))
  have r := InputQuerySource.Finish.transport (machine rest) c t donor
  have port : names.regions.symm "out" = "out" := by decide +kernel
  exact ⟨_, pin (front.concat (throughC.concat r)) (by rfl), (port ▸ relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateExecution
