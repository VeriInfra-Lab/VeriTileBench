import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateProjectionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjected

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs)
open NormalizationWords (withKeyWidth)
open CandidateProjectionBinding (names)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000

private theorem keep_input {s : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.symm.regions r = r) (data : MemoryAs s r n word) :
    MemoryAs (relabel names.symm s) r n word := by
  intro i hi
  change s.mem (names.symm.regions.symm r) i = word i
  rw [show names.symm.regions.symm r = r from
    (congrArg names.symm.regions.symm same).symm.trans
      (names.symm.regions.symm_apply_apply r)]
  exact data i hi

private theorem inputs_relabel {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) where
  wq := keep_input (by decide +kernel) input.wq
  gq := keep_input (by decide +kernel) input.gq
  projQ := keep_input (by decide +kernel) input.projQ
  wk := keep_input (by decide +kernel) input.wk
  gk := keep_input (by decide +kernel) input.gk
  projK := keep_input (by decide +kernel) input.projK
  wo := keep_input (by decide +kernel) input.wo
  tokens := keep_input (by decide +kernel) input.tokens

private theorem output_relabel {s : State Word} {r r' : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.regions r = r') (data : MemoryAs s r n word) :
    MemoryAs (relabel names s) r' n word := by
  intro i hi
  rw [← same, relabel_mem]
  exact data i hi

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_23" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (ProjectionRun.backend (withKeyWidth rest)) bounds (Kernels.candidate.surfaceBody.take 186) s t ∧
      Result t := by
  let M := ProjectionRun.backend (withKeyWidth rest)
  obtain ⟨t, donor, data⟩ := CandidateProjection.execute (AngleWords.profile (withKeyWidth rest))
    (relabel names.symm s) (inputs_relabel input)
  rw [AngleWords.width_profile rest] at donor
  have safe := CandidateProjectionBinding.capacities M (relabel names.symm s) donor.safe
  obtain ⟨executed, safe⟩ := CandidateProjectionBinding.bind.transfer M bounds s t donor.ran safe
  exact ⟨relabel names t, ⟨executed, safe⟩,
    { query := output_relabel (by decide +kernel) data.query
      latent := output_relabel (by decide +kernel) data.latent
      normalized := output_relabel (by decide +kernel) data.normalized
      keyHeads := output_relabel (by decide +kernel) data.keyHeads
      outputWeight := output_relabel (by decide +kernel) data.outputWeight }⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjected
