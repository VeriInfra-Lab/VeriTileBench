import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePrelude

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000

abbrev backend (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

abbrev HeadWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))

structure Ready (s : State Word) : Prop where
  queryHeads : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  latentKey : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
  rawKey : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  keyWeight : HeadWeights s
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) WitnessBounds.bounds (Kernels.candidate.surfaceBody.take 256) s t ∧ Ready t := by
  let body := CandidatePreludeSource.body
  obtain ⟨a, project, heads⟩ := local_mla_fa4_absorb_fwd.CandidateProjection.execute rest s input
  obtain ⟨b, queryRun, query, queryFrame⟩ := local_mla_fa4_absorb_fwd.QueryRotary.candidate rest a heads.query
  obtain ⟨t, keyRun, key, keyFrame⟩ := local_mla_fa4_absorb_fwd.KeyRotary.candidate rest b (keep queryFrame (by decide) heads.latent)
  have frame := queryFrame.append keyFrame
  have throughQuery := concatenate_prefix (body := body) (offset := 186) (count := 35) project queryRun
  have throughKey := concatenate_prefix (body := body) (offset := 221) (count := 35) throughQuery keyRun
  exact ⟨t, CandidatePreludeSource.transfer (backend rest) s t throughKey,
    ⟨keep frame (by decide) heads.query, keep keyFrame (by decide) query,
      keep frame (by decide) heads.normalized, keep frame (by decide) heads.latent, key, keep frame (by decide) heads.keyHeads,
      keep frame (by decide) heads.outputWeight⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePrelude
