import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.GradientArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyRmsWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QueryTailWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyInputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.GradientRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.SavedInputWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyRmsSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QueryTailSource.Project
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QueryTailSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QueryTailSource.InputAndStore
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.InputGradient
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open NumericalModel (model scoreOperand)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
private abbrev part (i n : Nat) := (Kernels.candidate.surfaceBody.drop i).take n
private abbrev caps := WitnessInput.bounds
private theorem keyNorm (rest : Algebra Word) (s : State Word) (saved : SavedInputWords.Saved s)
    (grad : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) caps (part 826 71) s t ∧ ZeroMemory t "candidate_vto_copy_61" 131072 := by
  open KeyRmsSource in
    obtain ⟨t, norm, zeros⟩ := KeyRmsWords.execute (scoreOperand rest) (relabel names.symm s)
      (source_memory (names := names) (by decide +kernel) saved.keyGain)
      (source_memory (names := names) (by decide +kernel) saved.keyInput)
      (source_memory (names := names) (by decide +kernel) saved.keyNorm)
      (source_memory (names := names) (by decide +kernel) grad)
    change Trace (local_mla_fa4_hd256_absorb_dx.GradientModel.candidate (scoreOperand rest)) _ _ _ _ at norm
    rw [GradientArithmetic.rms rest] at norm
    have data : MemoryAs (relabel names t) "candidate_vto_copy_61" 131072 (fun _ => bf plus16) :=
      target_memory (names := names) (by decide +kernel) zeros
    exact ⟨_, Normalize.transport _ s t norm, fun i hi => ⟨Bool.false, data i hi⟩⟩

private theorem queryZero {s : State Word} (data : ZeroMemory s "candidate_vcat_11" 393216) :
    ZeroMemory (relabel QueryTailSource.names.symm s) "candidate_vcat_5" 393216 := by
  intro i hi
  obtain ⟨sign, v⟩ := data i hi
  refine ⟨sign, ?_⟩
  change s.mem (QueryTailSource.names.regions "candidate_vcat_5") i = _
  rw [show QueryTailSource.names.regions "candidate_vcat_5" = "candidate_vcat_11" by decide +kernel, v]

theorem execute (rest : Algebra Word) (s : State Word) (saved : SavedInputWords.Saved s)
    (head : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16))
    (rotatedKey : ZeroMemory s "candidate_vadd_16" 16384) (rotatedQuery : ZeroMemory s "candidate_vcat_11" 393216) :
    ∃ t, Trace (model rest) caps (part 826 180) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, normalized, z⟩ := keyNorm rest s saved head
  obtain ⟨b, packed, keys⟩ := KeyConcat.execute (withLog rest) a z (zero_keep normalized (by decide +kernel) rotatedKey)
  obtain ⟨c, dotted, key⟩ := KeyInputDot.execute (withLog rest) b keys
    (keep (normalized.concat packed) (by decide +kernel) saved.keyWeight)
  have front := normalized.concat (packed.concat dotted)
  open QueryTailSource in
    have keyAt : (relabel names.symm c).mem "candidate_vmm_5" 0 = bf plus16 := by
      change c.mem (names.regions "candidate_vmm_5") 0 = _
      rw [show names.regions "candidate_vmm_5" = "candidate_vmm_9" by decide +kernel]
      exact key 0 (by decide)
    obtain ⟨t, qtail, answer⟩ := QueryTailWords.execute (withLog rest) (relabel names.symm c)
      (queryZero (zero_keep front (by decide +kernel) rotatedQuery))
      (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.queryHeads))
      (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.queryInput))
      (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.queryGain))
      (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.queryNorm))
      (source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) saved.queryWeight)) keyAt
    have layout : slice donorBody 761 8 ++ (slice donorBody 769 71 ++ slice donorBody 840 17) = slice donorBody 761 96 := rfl
    have actual := transfer (model rest) _ _ c t (join Project.correspondence (join Normalize.correspondence InputAndStore.correspondence))
      (FP.AbsorbCandidateBounds.append (Project.bounded _) (FP.AbsorbCandidateBounds.append (Normalize.bounded _) (InputAndStore.bounded _)))
      (pin qtail layout.symm)
    exact ⟨_, pin (front.concat actual) (by rfl), (relabel_mem names t "out" 0).trans answer⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.InputGradient
