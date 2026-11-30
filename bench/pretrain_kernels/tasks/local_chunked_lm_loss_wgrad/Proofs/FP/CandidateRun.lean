import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidatePrelude
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateOutput

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model bf f32 pred signed Filled Entire vocabSize)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_run (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : ∀ i, s.mem "input0" i = bf (inputWord i))
    (weights : Entire s "parameter0" (bf plus16)) (oldWeight : Entire s "candidate_vmul" (bf plus16))
    (labels : Entire s "parameter1" (signed 0))
    (selected : Entire s "parameter2" (f32 one32)) (upstream : Entire s "input1" (bf upstream16)) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.Kernels.candidate.surfaceBody s t ∧ t.mem "out" 64=bf unit16 := by
  obtain ⟨a,firstTrace,ws,ms,us,fr⟩ := candidate_prelude rest b fit s weights oldWeight selected upstream
  have xs : ∀ i, a.mem "input0" i = bf (inputWord i) := by
    intro i
    rw [fr "input0" i (by decide)]
    exact input i
  have ls : Entire a "parameter1" (signed 0) := by
    intro i
    rw [fr "parameter1" i (by decide)]
    exact labels i
  obtain ⟨b0,chunk0,word0,fr0⟩ := candidate_chunk0 rest b fit a xs ls ws ms us
  have xs0 : ∀ i, b0.mem "input0" i = bf (inputWord i) := by
    intro i
    rw [fr0 "input0" i (by decide)]
    exact xs i
  have ls0 : Entire b0 "parameter1" (signed 0) := by
    intro i
    rw [fr0 "parameter1" i (by decide)]
    exact ls i
  have ws0 : Entire b0 "candidate_vmul" (bf plus16) := by
    intro i
    rw [fr0 "candidate_vmul" i (by decide)]
    exact ws i
  have ms0 : Filled b0 "candidate_vto_copy" 320 (f32 one32) := by
    intro i inside
    rw [fr0 "candidate_vto_copy" i (by decide)]
    exact ms i inside
  have us0 : b0.mem "candidate_vto_copy_5" 0 = f32 vocabSize := by
    rw [fr0 "candidate_vto_copy_5" 0 (by decide)]
    exact us
  obtain ⟨b1,chunk1,word1,fr1⟩ := candidate_chunk1 rest b fit b0 xs0 ls0 ws0 ms0 us0 word0
  have xs1 : ∀ i, b1.mem "input0" i = bf (inputWord i) := by
    intro i
    rw [fr1 "input0" i (by decide)]
    exact xs0 i
  have ls1 : Entire b1 "parameter1" (signed 0) := by
    intro i
    rw [fr1 "parameter1" i (by decide)]
    exact ls0 i
  have ws1 : Entire b1 "candidate_vmul" (bf plus16) := by
    intro i
    rw [fr1 "candidate_vmul" i (by decide)]
    exact ws0 i
  have ms1 : Filled b1 "candidate_vto_copy" 320 (f32 one32) := by
    intro i inside
    rw [fr1 "candidate_vto_copy" i (by decide)]
    exact ms0 i inside
  have us1 : b1.mem "candidate_vto_copy_5" 0 = f32 vocabSize := by
    rw [fr1 "candidate_vto_copy_5" 0 (by decide)]
    exact us0
  obtain ⟨b2,chunk2,word2,fr2⟩ := candidate_chunk2 rest b fit b1 xs1 ls1 ws1 ms1 us1 word1
  have xs2 : ∀ i, b2.mem "input0" i = bf (inputWord i) := by
    intro i
    rw [fr2 "input0" i (by decide)]
    exact xs1 i
  have ls2 : Entire b2 "parameter1" (signed 0) := by
    intro i
    rw [fr2 "parameter1" i (by decide)]
    exact ls1 i
  have ws2 : Entire b2 "candidate_vmul" (bf plus16) := by
    intro i
    rw [fr2 "candidate_vmul" i (by decide)]
    exact ws1 i
  have ms2 : Filled b2 "candidate_vto_copy" 320 (f32 one32) := by
    intro i inside
    rw [fr2 "candidate_vto_copy" i (by decide)]
    exact ms1 i inside
  have us2 : b2.mem "candidate_vto_copy_5" 0 = f32 vocabSize := by
    rw [fr2 "candidate_vto_copy_5" 0 (by decide)]
    exact us1
  obtain ⟨b3,chunk3,word3,fr3⟩ := candidate_chunk3 rest b fit b2 xs2 ls2 ws2 ms2 us2 word2

  obtain ⟨out,last,seen,_⟩ := candidate_output rest b fit b3 word3
  refine ⟨out,?_,seen⟩
  rw [candidate_source]
  simpa only [List.append_assoc] using firstTrace.concat (chunk0.concat (chunk1.concat (chunk2.concat (chunk3.concat last))))

#axiomsClean candidate_run

end
end VeriTile.Triton.FP.ChunkedLM.WGrad
