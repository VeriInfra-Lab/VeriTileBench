import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateHeadSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate50MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateHeadProducts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

private abbrev names := CandidateHeadSource.names
private abbrev donorBounds := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev donor :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody

private theorem donor_source :
    candidate49.surfaceBody ++ candidate50.surfaceBody = (donor.drop 256).take 8 := rfl

private theorem normalized_port :
    names.regions "candidate_vto_copy_19" = "candidate_vto_copy_23" := by decide +kernel

private theorem weight_port :
    names.regions "candidate_vto_copy_5" = "candidate_vto_copy_5" := by decide +kernel

private theorem heads_port :
    names.regions "candidate_vbmm" = "candidate_vbmm_2" := by decide +kernel

private theorem values_port :
    names.regions "candidate_vbmm_1" = "candidate_vbmm_3" := by decide +kernel

#axiomsClean donor_source
#axiomsClean normalized_port
#axiomsClean weight_port
#axiomsClean heads_port
#axiomsClean values_port

theorem execute (M : Algebra Word) (s : State Word)
    (normalized : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf one16))
    (weight : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))) :
    ∃ t, Trace (model M) BufferBounds.bounds ((SourceLayout.candidate.drop 301).take 8) s t ∧
      MemoryAs t "candidate_vbmm_2" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let initial := relabel names.symm s
  have input := source_memory normalized_port normalized
  have weights := source_memory weight_port weight
  obtain ⟨a, headRun, keepHead, heads⟩ := executeWordsCandidate49 M donorBounds initial
    input weights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, valueRun, keepValue, values⟩ := executeWordsCandidate50 M donorBounds a
    (fun i h => (keepHead "candidate_vto_copy_19" i (Or.inl (by decide))).trans (input i h))
    (fun i h => (keepHead "candidate_vto_copy_5" i (Or.inl (by decide))).trans (weights i h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have preserved : MemoryAs b "candidate_vbmm" 262144
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) :=
    fun i h => (keepValue "candidate_vbmm" i (Or.inl (by decide))).trans (heads i h)
  have ran : Trace (model M) donorBounds ((donor.drop 256).take 8) initial b :=
    donor_source ▸ headRun.concat valueRun
  exact ⟨relabel names b, CandidateHeadSource.transport (model M) s b ran,
    target_memory heads_port preserved, target_memory values_port values⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateHeadProducts
