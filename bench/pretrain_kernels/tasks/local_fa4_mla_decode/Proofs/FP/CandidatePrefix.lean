import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate2Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate5Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ValueProducts
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate0Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate1Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate3Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate4Step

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

theorem selected_frame {s t : State Word} {written : RegionName} (input : SelectedInputs s)
    (frame : MatrixFrame written s t)
    (q : ("input0":RegionName) ≠ written := by decide) (k : ("input1":RegionName) ≠ written := by decide)
    (qv : ("input2":RegionName) ≠ written := by decide) (kv : ("input3":RegionName) ≠ written := by decide) :
    SelectedInputs t := by
  constructor
  · intro i; rw [frame "input0" i q]; exact input.query i
  · intro i; rw [frame "input1" i k]; exact input.key i
  · intro i; rw [frame "input2" i qv]; exact input.queryValue i
  · intro i; rw [frame "input3" i kv]; exact input.keyValue i

#axiomsClean selected_frame

theorem candidate_prefix (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b (candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody) s t ∧ (∀ j : Fin 256, t.mem "candidate_vbmm" j.val=f32Cell midpoint) ∧
      (∀ j : Fin 256, t.mem "candidate_vbmm_1" j.val=f32Cell zero32) ∧ ValueZeros t := by
  obtain ⟨s0,t0⟩ := stepCandidate0 rest b fit s
  have actual0 : s0=(runCandidate0 rest 512 s).val :=
    resultOfRun t0 (by rw [←widthCandidate0_exact]; exact (runCandidate0 rest 512 s).property)
  obtain ⟨s1,t1⟩ := stepCandidate1 rest b fit s0
  have actual1 : s1=(runCandidate1 rest 16384 s0).val :=
    resultOfRun t1 (by rw [←widthCandidate1_exact]; exact (runCandidate1 rest 16384 s0).property)
  have q : CandidateQuery s1 := by
    intro i
    rw [t1.frame "candidate_vto_copy" i.val (Or.inl (by decide)),actual0]
    exact candidate_query_prefix rest 512 s selected i (by have := i.isLt; omega)
  have after0 : SelectedInputs s0 := selected_frame (written:="candidate_vto_copy") selected
    (fun r i different => t0.frame r i (Or.inl different))
  have k : CandidateKey s1 := by
    intro j i
    rw [actual1]
    apply candidate_key_prefix rest 16384 s0 after0 j i
    have := j.isLt
    have := i.isLt
    omega
  obtain ⟨s2,t2,f2,score⟩ := execute_candidate2_grouped rest b fit s1 q k
  have after1 : SelectedInputs s1 :=
    selected_frame (written:="candidate_vto_copy_1") after0 (fun r i other=>t1.frame r i (Or.inl other))
  have after2 : SelectedInputs s2 := selected_frame after1 f2
  obtain ⟨s3,t3⟩ := stepCandidate3 rest b fit s2
  have actual3 : s3=(runCandidate3 rest 4096 s2).val :=
    resultOfRun t3 (by rw [←widthCandidate3_exact]; exact (runCandidate3 rest 4096 s2).property)
  obtain ⟨s4,t4⟩ := stepCandidate4 rest b fit s3
  have actual4 : s4=(runCandidate4 rest 131072 s3).val :=
    resultOfRun t4 (by rw [←widthCandidate4_exact]; exact (runCandidate4 rest 131072 s3).property)
  have after3 : SelectedInputs s3 :=
    selected_frame (written:="candidate_vto_copy_2") after2 (fun r i other=>t3.frame r i (Or.inl other))
  have q0 : CandidateQueryZeros s4 := by
    intro i hi
    rw [t4.frame "candidate_vto_copy_2" i (Or.inl (by decide)),actual3]
    exact candidate_query_values rest 4096 s2 after2 i hi
  have k0 : CandidateKeyZeros s4 := by
    intro i hi
    rw [actual4]
    exact candidate_key_values rest 131072 s3 after3 i hi
  obtain ⟨s5,t5,f5,result⟩ := execute_candidate5_grouped rest b fit s4 q0 k0
  refine ⟨s5,t0.trace.concat (t1.trace.concat (t2.concat (t3.trace.concat (t4.trace.concat t5)))),?_,result,?_⟩
  · intro j
    rw [f5 "candidate_vbmm" j.val (by decide),t4.frame "candidate_vbmm" j.val (Or.inl (by decide)),
      t3.frame "candidate_vbmm" j.val (Or.inl (by decide))]
    exact score j
  · exact (selected_frame (selected_frame (written:="candidate_vto_copy_3") after3
      (fun r i other=>t4.frame r i (Or.inl other))) f5).keyValue

#axiomsClean candidate_prefix
end
end VeriTile.Triton.FP.FA4MLA.Decode
