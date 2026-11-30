import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (logitCell probabilityCell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17500000
attribute [local irreducible] Transfers

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout.candidate
private abbrev target := Kernels.candidate.surfaceBody
private abbrev oldLimits := ReferenceTransport.oldBounds
private abbrev newLimits := ReferenceTransport.bounds

private def firstPorts : List RegionName :=
  ["candidate_vcat_7",
   "candidate_vmasked_fill_4",
   "candidate_vsoftmax_2",
   "candidate_vto_copy_18",
   "candidate_vto_copy_37"]

private theorem first_capacity (r : RegionName) (used : r ∈ firstPorts) :
    oldLimits r = sourceBounds CandidateSource.firstNormalizeNames newLimits r := by
  have checked : firstPorts.all (fun p => decide (oldLimits p = sourceBounds CandidateSource.firstNormalizeNames newLimits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem first_bounds (M : Algebra Word) :
    Transfers M oldLimits (sourceBounds CandidateSource.firstNormalizeNames newLimits) ((donor.drop 328).take 21) := by
  prove_bound_transfer first_capacity

attribute [local irreducible] Kernels.candidate relabel in
theorem first (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (backend rest) newLimits ((target.drop 329).take 21) s t ∧
      MemoryAs t "candidate_vcat_2" 132096 logitCell ∧
      MemoryAs t "candidate_vsoftmax" 132096 probabilityCell := by
  let seed := relabel CandidateSource.firstNormalizeNames.symm s
  obtain ⟨t, ran, logits, weights⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization.first.execute
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog rest) seed
      (source_memory (names := CandidateSource.firstNormalizeNames) (by decide +kernel) scores)
      (source_memory (names := CandidateSource.firstNormalizeNames) (by decide +kernel) sink)
  have safe := trace (backend rest) oldLimits (sourceBounds CandidateSource.firstNormalizeNames newLimits) _
    (first_bounds (backend rest)) seed ran.safe
  exact ⟨relabel CandidateSource.firstNormalizeNames t, CandidateSource.firstNormalization.transfer_trace (backend rest) newLimits s t ran.ran safe,
    target_memory (by decide +kernel) logits, target_memory (by decide +kernel) weights⟩

#axiomsClean first

private def secondPorts : List RegionName :=
  ["candidate_vcat_8",
   "candidate_vmasked_fill_5",
   "candidate_vsoftmax_3",
   "candidate_vto_copy_18",
   "candidate_vto_copy_41"]

private theorem second_capacity (r : RegionName) (used : r ∈ secondPorts) :
    oldLimits r = sourceBounds CandidateSource.secondNormalizeNames newLimits r := by
  have checked : secondPorts.all (fun p => decide (oldLimits p = sourceBounds CandidateSource.secondNormalizeNames newLimits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem second_bounds (M : Algebra Word) :
    Transfers M oldLimits (sourceBounds CandidateSource.secondNormalizeNames newLimits) ((donor.drop 405).take 21) := by
  prove_bound_transfer second_capacity

attribute [local irreducible] Kernels.candidate relabel in
theorem second (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (backend rest) newLimits ((target.drop 433).take 21) s t ∧
      MemoryAs t "candidate_vcat_3" 132096 logitCell ∧
      MemoryAs t "candidate_vsoftmax_1" 132096 probabilityCell := by
  let seed := relabel CandidateSource.secondNormalizeNames.symm s
  obtain ⟨t, ran, logits, weights⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization.second.execute
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog rest) seed
      (source_memory (names := CandidateSource.secondNormalizeNames) (by decide +kernel) scores)
      (source_memory (names := CandidateSource.secondNormalizeNames) (by decide +kernel) sink)
  have safe := trace (backend rest) oldLimits (sourceBounds CandidateSource.secondNormalizeNames newLimits) _
    (second_bounds (backend rest)) seed ran.safe
  exact ⟨relabel CandidateSource.secondNormalizeNames t, CandidateSource.secondNormalization.transfer_trace (backend rest) newLimits s t ran.ran safe,
    target_memory (by decide +kernel) logits, target_memory (by decide +kernel) weights⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateNormalization
