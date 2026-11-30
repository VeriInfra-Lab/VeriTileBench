import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.LogitWords
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ValueProducts
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate10Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate11Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate6Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate7Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate8Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate9Step

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_logits (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (a : ∀ j : Fin 256, s.mem "candidate_vbmm" j.val=f32Cell midpoint)
    (b0 : ∀ j : Fin 256, s.mem "candidate_vbmm_1" j.val=f32Cell zero32) (values : ValueZeros s) :
    ∃ t, Trace (model rest) b (candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody) s t ∧ (∀ j : Fin 256, t.mem "candidate_vmasked_fill" j.val=f32Cell candidateLogit) ∧ ValueZeros t := by
  obtain ⟨s6,t6⟩ := stepCandidate6 rest b fit s
  have actual6 : s6=(runCandidate6 rest 2048 s).val :=
    resultOfRun t6 (by rw [←widthCandidate6_exact]; exact (runCandidate6 rest 2048 s).property)
  obtain ⟨s7,t7⟩ := stepCandidate7 rest b fit s6
  have actual7 : s7=(runCandidate7 rest 2048 s6).val :=
    resultOfRun t7 (by rw [←widthCandidate7_exact]; exact (runCandidate7 rest 2048 s6).property)
  obtain ⟨s8,t8⟩ := stepCandidate8 rest b fit s7
  have actual8 : s8=(runCandidate8 rest 1 s7).val :=
    resultOfRun t8 (by rw [←widthCandidate8_exact]; exact (runCandidate8 rest 1 s7).property)
  obtain ⟨s9,t9⟩ := stepCandidate9 rest b fit s8
  have actual9 : s9=(runCandidate9 rest 1 s8).val :=
    resultOfRun t9 (by rw [←widthCandidate9_exact]; exact (runCandidate9 rest 1 s8).property)
  obtain ⟨s10,t10⟩ := stepCandidate10 rest b fit s9
  have actual10 : s10=(runCandidate10 rest 256 s9).val :=
    resultOfRun t10 (by rw [←widthCandidate10_exact]; exact (runCandidate10 rest 256 s9).property)
  obtain ⟨s11,t11⟩ := stepCandidate11 rest b fit s10
  have actual11 : s11=(runCandidate11 rest 2048 s10).val :=
    resultOfRun t11 (by rw [←widthCandidate11_exact]; exact (runCandidate11 rest 2048 s10).property)
  have added (j : Fin 256) : s6.mem "candidate_vadd" j.val=f32Cell midpoint := by
    rw [actual6]
    exact candidate_sum rest 2048 s a b0 j (by have := j.isLt; omega)
  have scaled (j : Fin 256) : s7.mem "candidate_vmul" j.val=f32Cell candidateLogit := by
    rw [actual7]
    exact candidate_scale rest 2048 s6 added j (by have := j.isLt; omega)
  have base : s8.mem "candidate_vadd_1" 0=Cell.mk .int 256 := by
    rw [actual8]
    exact candidate_position_base rest 1 s7 (by decide)
  have position : s9.mem "candidate_vsub" 0=Cell.mk .int 255 := by
    rw [actual9]
    exact candidate_position_word rest 1 s8 base (by decide)
  have flags (j : Fin 256) : s10.mem "candidate_vgt" j.val=Cell.mk .bool Bool.false := by
    rw [actual10]
    exact candidate_mask_predicate rest 256 s9 position j j.isLt
  have visible (j : Fin 256) : s10.mem "candidate_vmul" j.val=f32Cell candidateLogit := by
    rw [t10.frame "candidate_vmul" j.val (Or.inl (by decide)),
      t9.frame "candidate_vmul" j.val (Or.inl (by decide)),t8.frame "candidate_vmul" j.val (Or.inl (by decide))]
    exact scaled j
  refine ⟨s11,t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat t11.trace)))),?_,?_⟩
  · intro j
    rw [actual11]
    exact candidate_visible_logits rest 2048 s10 flags visible j (by have := j.isLt; omega)
  · intro i
    rw [t11.frame "input3" i (Or.inl (by decide)),t10.frame "input3" i (Or.inl (by decide)),
      t9.frame "input3" i (Or.inl (by decide)),t8.frame "input3" i (Or.inl (by decide)),
      t7.frame "input3" i (Or.inl (by decide)),t6.frame "input3" i (Or.inl (by decide))]
    exact values i

#axiomsClean candidate_logits
end
end VeriTile.Triton.FP.FA4MLA.Decode
