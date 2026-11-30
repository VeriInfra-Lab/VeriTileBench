import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateMask
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate6Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate7Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate8Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate9Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate10Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate11Step

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidateLogits (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (a : s.mem "candidate_vbmm" 0=f32Cell zero32)
    (b0 : s.mem "candidate_vbmm_1" 0=f32Cell zero32) (values : ValueZeros s) :
    ∃ t, Trace (model rest) b (candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody) s t ∧
      (∀ j : Fin 128, t.mem "candidate_vmasked_fill" j.val=f32Cell (replacementLogit j)) ∧ ValueZeros t := by
  obtain ⟨s6,t6⟩ := stepCandidate6 rest b fit s
  have actual6 : s6=(runCandidate6 rest 131072 s).val :=
    resultOfRun t6 (by rw [←widthCandidate6_exact]; exact (runCandidate6 rest 131072 s).property)
  obtain ⟨s7,t7⟩ := stepCandidate7 rest b fit s6
  have actual7 : s7=(runCandidate7 rest 131072 s6).val :=
    resultOfRun t7 (by rw [←widthCandidate7_exact]; exact (runCandidate7 rest 131072 s6).property)
  obtain ⟨s8,t8⟩ := stepCandidate8 rest b fit s7
  have actual8 : s8=(runCandidate8 rest 128 s7).val :=
    resultOfRun t8 (by rw [←widthCandidate8_exact]; exact (runCandidate8 rest 128 s7).property)
  obtain ⟨s9,t9⟩ := stepCandidate9 rest b fit s8
  have actual9 : s9=(runCandidate9 rest 128 s8).val :=
    resultOfRun t9 (by rw [←widthCandidate9_exact]; exact (runCandidate9 rest 128 s8).property)
  obtain ⟨s10,t10⟩ := stepCandidate10 rest b fit s9
  have actual10 : s10=(runCandidate10 rest 16384 s9).val :=
    resultOfRun t10 (by rw [←widthCandidate10_exact]; exact (runCandidate10 rest 16384 s9).property)
  obtain ⟨s11,t11⟩ := stepCandidate11 rest b fit s10
  have actual11 : s11=(runCandidate11 rest 131072 s10).val :=
    resultOfRun t11 (by rw [←widthCandidate11_exact]; exact (runCandidate11 rest 131072 s10).property)
  have added : s6.mem "candidate_vadd" 0=f32Cell zero32 := by
    rw [actual6]; exact candidate_score_sum rest 131072 s a b0 (by decide)
  have scaled : s7.mem "candidate_vmul" 0=f32Cell zero32 := by
    rw [actual7]; exact candidate_score_scale rest 131072 s6 added (by decide)
  have base : s8.mem "candidate_vadd_1" 0=Cell.mk .int 128 := by
    rw [actual8]; exact candidate_position_base rest 128 s7 (by decide)
  have position : s9.mem "candidate_vsub" 0=Cell.mk .int 0 := by
    rw [actual9]; exact candidate_position_word rest 128 s8 base (by decide)
  have flags (j : Fin 128) : s10.mem "candidate_vgt" j.val=Cell.mk .bool (decide (j.val≠0)) := by
    rw [actual10]
    exact candidate_mask_predicate rest 16384 s9 position j (by have := j.isLt; omega)
  have visible : s10.mem "candidate_vmul" 0=f32Cell zero32 := by
    rw [t10.frame "candidate_vmul" 0 (Or.inl (by decide)),
      t9.frame "candidate_vmul" 0 (Or.inl (by decide)),t8.frame "candidate_vmul" 0 (Or.inl (by decide))]
    exact scaled
  refine ⟨s11,t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat t11.trace)))),?_,?_⟩
  · intro j
    rw [actual11]
    exact candidate_replaces_mask rest 131072 s10 flags visible j (by have := j.isLt; omega)
  · intro j
    rw [t11.frame "input3" j (Or.inl (by decide)),t10.frame "input3" j (Or.inl (by decide)),
      t9.frame "input3" j (Or.inl (by decide)),t8.frame "input3" j (Or.inl (by decide)),
      t7.frame "input3" j (Or.inl (by decide)),t6.frame "input3" j (Or.inl (by decide))]
    exact values j

#axiomsClean candidateLogits

end
end VeriTile.Triton.FP.FA4MLA.Prefill
