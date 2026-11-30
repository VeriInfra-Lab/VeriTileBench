import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotaryScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateLatentDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateMaskedValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateSecondRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateSuffixBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateSuffixDonor

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd
open ProjectionPrelude (Inputs)
open NormalizationWords (withKeyWidth)
open BufferBounds (bounds)
open CandidateSuffixBinding (names)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 26000000

private abbrev surface := Kernels.candidate.surfaceBody
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend (withKeyWidth rest)
private abbrev limits := sourceBounds names bounds

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem keep_first {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {word : Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : CandidateFirstRowWords.First s r word) : CandidateFirstRowWords.First t r word := by
  intro g
  exact (preserved M r (g.val * 16384) code readonly s t ran.ran).trans (data g)

private theorem capacities : CandidateSuffixDonor.Capacities limits := by
  constructor <;> decide +kernel

private theorem finish (M : Algebra Word) (s : State Word)
    (values : ValueDot64.FirstValueRows s)
    (keys : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds ((surface.drop 463).take 29) s t ∧ t.mem "out" 0 = bf plus16 := by
  have valueInput : ValueDot64.FirstValueRows (relabel names.symm s) := by
    intro g lane
    exact (relabel_mem names.symm s "candidate_vmm_4" _).trans (values g lane)
  obtain ⟨t, ran, data⟩ := CandidateSuffixDonor.execute M limits (relabel names.symm s)
    capacities valueInput (source_memory (by decide +kernel) keys)
    (source_memory (by decide +kernel) output)
  obtain ⟨executed, safe⟩ := CandidateSuffixBinding.bind.transfer (model M) bounds s t ran.ran ran.safe
  exact ⟨relabel names t, ⟨executed, safe⟩, (relabel_mem names t "out" 0).trans data⟩

private theorem concatenate {M : Algebra Word} {s t u : State Word} (offset span : Nat)
    (initial : Trace M bounds (surface.take offset) s t)
    (tail : Trace M bounds ((surface.drop offset).take span) t u) :
    Trace M bounds (surface.take (offset + span)) s u := by
  exact (List.take_add (l := surface) (i := offset) (j := span)).symm ▸ initial.concat tail

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds surface s t ∧ t.mem "out" 0 = bf plus16 := by
  let restWithAngles := AngleWords.profile (withKeyWidth rest)
  let M := witnessRest restWithAngles
  obtain ⟨a, prepared, data⟩ := CandidateAttentionInput.execute rest s input
  obtain ⟨b, rotary, seen⟩ := CandidateRotaryScore.execute M a data.query data.key
  obtain ⟨c, latent, score⟩ := CandidateLatentDot.execute M b
    (keep rotary (by decide +kernel) data.absorbed)
    (keep rotary (by decide +kernel) data.projected.normalized)
  obtain ⟨d, first, firstValues⟩ := CandidateMaskedValues.execute restWithAngles c
    (keep_first latent (by decide +kernel) seen) score
    (keep (rotary.concat latent) (by decide +kernel) data.projected.normalized)
  obtain ⟨e, second⟩ := CandidateSecondRun.execute M d
  have weightsPreserved := rotary.concat (latent.concat (first.concat second))
  have valuePreserved : ValueDot64.FirstValueRows e := by
    intro g lane
    exact (preserved (backend rest) "candidate_vmm_4" (g.val * 65536 + lane.val)
      _ (by decide +kernel) d e second.ran).trans (firstValues g lane)
  obtain ⟨t, tail, word⟩ := finish M e valuePreserved
    (keep weightsPreserved (by decide +kernel) data.projected.keyHeads)
    (keep weightsPreserved (by decide +kernel) data.projected.outputWeight)
  have at319 := concatenate 315 4 prepared rotary
  have at337 := concatenate 319 18 at319 latent
  have at388 := concatenate 337 51 at337 first
  have at463 := concatenate 388 75 at388 second
  have at492 := concatenate 463 29 at463 tail
  have complete : surface.take 492 = surface := List.take_of_length_le (by decide +kernel)
  exact ⟨t, complete ▸ at492, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateExecution
