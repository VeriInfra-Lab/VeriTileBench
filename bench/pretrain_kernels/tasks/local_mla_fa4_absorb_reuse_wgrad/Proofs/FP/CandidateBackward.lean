import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.JoinWeightSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_lseonly_dx.ForwardHeadValues (Output)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open JoinWeightSource (donorBody targetBody limits former names slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12500000

structure Joined (s : State Word) : Prop where
  key : MemoryAs s (names.regions (CandidateGradientJoinPlans.output .key)) 393216 (fun _ => bf plus16)
  value : MemoryAs s (names.regions (CandidateGradientJoinPlans.output .value)) 262144 (fun _ => bf plus16)

private structure NumericJoined (s : State Word) : Prop where
  key : MemoryAs s (CandidateGradientJoinPlans.output .key) 393216 (fun _ => bf plus16)
  value : MemoryAs s (CandidateGradientJoinPlans.output .value) 262144 (fun _ => bf plus16)

private theorem donor_layout :
    slice donorBody 677 5 ++ (slice donorBody 682 5) =
      slice donorBody 677 10 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem join (rest : Algebra Word) (s : State Word)
    (first : CandidateAdjoints.Ready .first s) (second : CandidateAdjoints.Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 706 10) s t ∧ Joined t := by
  let seed := relabel names.symm s
  obtain ⟨s1, runKey, key⟩ := CandidateGradientJoin.execute rest .key seed
    (source_memory (names := names) (by decide +kernel) first.key)
    (source_memory (names := names) (by decide +kernel) second.key)
  obtain ⟨t, runValue, value⟩ := CandidateGradientJoin.execute rest .value s1
    (keep runKey (by decide +kernel) (source_memory (names := names) (by decide +kernel) first.value))
    (keep runKey (by decide +kernel) (source_memory (names := names) (by decide +kernel) second.value))
  have ran := pin (runKey.concat (runValue)) donor_layout
  have facts : NumericJoined t :=
    ⟨keep (runValue) (by decide +kernel) key,
      value⟩
  exact ⟨relabel names t, JoinWeightSource.Pack.transport (backend rest) s t ran,
    ⟨target_memory (names := names) rfl facts.key,
      target_memory (names := names) rfl facts.value⟩⟩

private theorem layout :
    slice targetBody 488 109 ++ (slice targetBody 597 109 ++ slice targetBody 706 10) =
      slice targetBody 488 228 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : CandidateProjections.Ready s) (heads : Output s) (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 488 228) s t ∧ Joined t := by
  obtain ⟨a, first, left⟩ := CandidateAdjoints.execute rest .first s input heads logs
  have next : CandidateProjections.Ready a :=
    ⟨keep first (by decide +kernel) input.query, keep first (by decide +kernel) input.key,
      keep first (by decide +kernel) input.upstream, keep first (by decide +kernel) input.value⟩
  obtain ⟨b, second, right⟩ := CandidateAdjoints.execute rest .second a next
    (keep first (by decide +kernel) heads) (keep first (by decide +kernel) logs)
  have kept : CandidateAdjoints.Ready .first b :=
    ⟨keep second (by decide +kernel) left.key,
      keep second (by decide +kernel) left.value⟩
  obtain ⟨t, packed, words⟩ := join rest b kept right
  exact ⟨t, pin (first.concat (second.concat packed)) layout, words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateBackward
