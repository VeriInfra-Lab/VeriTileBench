import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidatePrelude
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate63Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate63ScalarWords

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (input : Entire s "input0" (bf plus16))
    (weights : Entire s "parameter0" (bf plus16)) (oldWeight : Entire s "candidate_vmul" (bf plus16))
    (labels : Entire s "parameter1" (signed 0)) (selected : Entire s "parameter2" (f32 one32)) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_fwd.Kernels.candidate.surfaceBody s t ∧ t.mem "out" 0=f32 candidateWord := by
  obtain ⟨a,t0,m0,w0,f0⟩ := candidate_prelude rest b fit s weights oldWeight selected
  have x0 : Entire a "input0" (bf plus16) := by
    intro i
    rw [f0 "input0" i (by decide)]
    exact input i
  have l0 : Entire a "parameter1" (signed 0) := by
    intro i
    rw [f0 "parameter1" i (by decide)]
    exact labels i
  obtain ⟨b0,t3,c0,k0⟩ := candidate_chunk0 rest b fit a x0 w0 l0 m0
  have x1 : Entire b0 "input0" (bf plus16) := by
    intro a
    rw [k0 "input0" a (by decide)]
    exact x0 a
  have l1 : Entire b0 "parameter1" (signed 0) := by
    intro a
    rw [k0 "parameter1" a (by decide)]
    exact l0 a
  have w1 : Entire b0 "candidate_vmul" (bf plus16) := by
    intro a
    rw [k0 "candidate_vmul" a (by decide)]
    exact w0 a
  have m1 : Filled b0 "candidate_vto_copy" 320 (f32 one32) := by
    intro a ha
    rw [k0 "candidate_vto_copy" a (by decide)]
    exact m0 a ha
  obtain ⟨b1,t18,c1,k1⟩ := candidate_chunk1 rest b fit b0 (chunk96) x1 w1 l1 m1 c0
  have x2 : Entire b1 "input0" (bf plus16) := by
    intro a
    rw [k1 "input0" a (by decide)]
    exact x1 a
  have l2 : Entire b1 "parameter1" (signed 0) := by
    intro a
    rw [k1 "parameter1" a (by decide)]
    exact l1 a
  have w2 : Entire b1 "candidate_vmul" (bf plus16) := by
    intro a
    rw [k1 "candidate_vmul" a (by decide)]
    exact w1 a
  have m2 : Filled b1 "candidate_vto_copy" 320 (f32 one32) := by
    intro a ha
    rw [k1 "candidate_vto_copy" a (by decide)]
    exact m1 a ha
  obtain ⟨b2,t33,c2,k2⟩ := candidate_chunk2 rest b fit b1 (FP.add .ieeeValue chunk96 chunk96) x2 w2 l2 m2 c1
  have x3 : Entire b2 "input0" (bf plus16) := by
    intro a
    rw [k2 "input0" a (by decide)]
    exact x2 a
  have l3 : Entire b2 "parameter1" (signed 0) := by
    intro a
    rw [k2 "parameter1" a (by decide)]
    exact l2 a
  have w3 : Entire b2 "candidate_vmul" (bf plus16) := by
    intro a
    rw [k2 "candidate_vmul" a (by decide)]
    exact w2 a
  have m3 : Filled b2 "candidate_vto_copy" 320 (f32 one32) := by
    intro a ha
    rw [k2 "candidate_vto_copy" a (by decide)]
    exact m2 a ha
  obtain ⟨b3,t48,c3,k3⟩ := candidate_chunk3 rest b fit b2 (FP.add .ieeeValue (FP.add .ieeeValue chunk96 chunk96) chunk96) x3 w3 l3 m3 c2
  have seen : b3.mem "candidate_vadd_3" 0=f32 candidateWord := by
    exact c3.trans (congrArg f32 merge_sums)
  obtain ⟨out,tx⟩ := stepCandidate63 rest b fit b3
  have actual : out=(runCandidate63 rest 1 b3).val :=
    resultOfRun tx (by rw [←widthCandidate63_exact]; exact (runCandidate63 rest 1 b3).property)
  refine ⟨out,?_,?_⟩
  · rw [candidate_source]
    simpa only [List.append_assoc] using t0.concat (t3.concat (t18.concat (t33.concat (t48.concat tx.trace))))
  · rw [actual]
    exact observe_candidate63 rest b3 candidateWord seen

#axiomsClean candidate_run

end
end VeriTile.Triton.FP.ChunkedLM
