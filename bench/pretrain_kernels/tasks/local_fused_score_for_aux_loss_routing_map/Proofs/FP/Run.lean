import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.BeforeRanks
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RankSelection
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.Finish
namespace VeriTile.Triton.FP.FusedRouteBias.AuxMap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Agree)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000

private theorem original_code : VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.Kernels.original.surfaceBody =
    originalPrepareCode ++ rankOriginalCode ++ finishOriginalCode := rfl

private theorem candidate_code : VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.Kernels.candidate.surfaceBody =
    candidatePrepareCode ++ rankCandidateCode ++ finishCandidateCode := rfl

def originalWrites : List Window := prepareOriginalWrites++rankOriginalWrites++finishOriginalWrites

def candidateWrites : List Window := prepareCandidateWrites++rankCandidateWrites++finishCandidateWrites

def needs : List Window := [
  (("input0" : RegionName),32768),
  (("out" : RegionName),32768),
  (("literal_nan" : RegionName),1),
  (("vsigmoid" : RegionName),32768),
  (("vsum_1" : RegionName),256),
  (("vadd" : RegionName),256),
  (("vdiv" : RegionName),32768),
  (("visnan" : RegionName),32768),
  (("vwhere" : RegionName),32768),
  (("vsort_value" : RegionName),32768),
  (("vsort_index" : RegionName),32768),
  (("vto_copy" : RegionName),32768),
  (("vscatter" : RegionName),32768),
  (("vto_copy_1" : RegionName),32768),
  (("vto_copy_2" : RegionName),32768),
  (("candidate_vsigmoid" : RegionName),32768),
  (("candidate_vsum_1" : RegionName),256),
  (("candidate_vadd" : RegionName),256),
  (("candidate_vdiv" : RegionName),32768),
  (("candidate_vsort_value" : RegionName),32768),
  (("candidate_vsort_index" : RegionName),32768),
  (("candidate_vscatter" : RegionName),32768),
  (("candidate_vto_copy" : RegionName),32768)]

structure Execution (rest : Algebra Value32) (b : RegionName→Nat) (s x y : State Value32) : Prop where
  reference : Trace (selected rest) b VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.Kernels.original.surfaceBody s x
  candidate : Trace (selected rest) b VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.Kernels.candidate.surfaceBody s y
  same : Agree 32768 x y "out" "out"
  originalFrame : Frames originalWrites s x
  candidateFrame : Frames candidateWrites s y

theorem execute (rest : Algebra Value32) (b : RegionName→Nat) (s : State Value32)
    (bounded : ∀ q ∈ needs, q.2≤b q.1) :
    ∃ x y, Execution rest b s x y := by
  have op : ∀ q ∈ prepareOriginalWrites, q.2≤b q.1 := by
    intro q found
    apply bounded
    simp [prepareOriginalWrites] at found
    rcases found with h|h|h|h|h|h|h <;> subst q <;> simp [needs]
  have cp : ∀ q ∈ prepareCandidateWrites, q.2≤b q.1 := by
    intro q found
    apply bounded
    simp [prepareCandidateWrites] at found
    rcases found with h|h|h|h <;> subst q <;> simp [needs]
  have os : ∀ q ∈ finishOriginalWrites, q.2≤b q.1 := by
    intro q found
    apply bounded
    simp [finishOriginalWrites] at found
    rcases found with h|h|h|h|h <;> subst q <;> simp [needs]
  have cs : ∀ q ∈ finishCandidateWrites, q.2≤b q.1 := by
    intro q found
    apply bounded
    simp [finishCandidateWrites] at found
    rcases found with h|h|h <;> subst q <;> simp [needs]
  obtain ⟨a,c,start⟩ := prepare rest b s op cp (bounded ("input0",32768) (by simp [needs]))
  obtain ⟨x,y,rank⟩ := select rest b a c
    (bounded ("vwhere",32768) (by simp [needs]))
    (bounded ("candidate_vdiv",32768) (by simp [needs]))
    (bounded ("vsort_value",32768) (by simp [needs]))
    (bounded ("candidate_vsort_value",32768) (by simp [needs]))
    (bounded ("vsort_index",32768) (by simp [needs]))
    (bounded ("candidate_vsort_index",32768) (by simp [needs])) start.data
  obtain ⟨outA,outB,result⟩ := finish rest b x y os cs
    (bounded ("vsort_index",32768) (by simp [needs]))
    (bounded ("candidate_vsort_index",32768) (by simp [needs])) rank.indices
  refine ⟨outA,outB,?_,?_,result.same,?_,?_⟩
  · rw [original_code]
    exact start.originalTrace.concat (rank.originalTrace.concat result.reference)
  · rw [candidate_code]
    exact start.candidateTrace.concat (rank.candidateTrace.concat result.candidate)
  · exact start.originalFrame.append (rank.originalFrame.append result.originalFrame)
  · exact start.candidateFrame.append (rank.candidateFrame.append result.candidateFrame)

#axiomsClean execute
end
end VeriTile.Triton.FP.FusedRouteBias.AuxMap
