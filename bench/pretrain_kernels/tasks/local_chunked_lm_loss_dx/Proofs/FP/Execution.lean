import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Chunk0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Chunk1
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Chunk2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Chunk3
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Bookend33_160
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate160Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 29000000

def candidateWrites : List (RegionName × Nat) :=
  preludeWrites ++ writes0 ++ writes1 ++ writes2 ++ writes3 ++ [(("out" : RegionName),20480)]

structure FullRun (rest : Algebra Word) (b : RegionName → Nat) (seed left right : State Word) : Prop where
  oldTrace : Trace (model rest) b Kernels.original.surfaceBody seed left
  newTrace : Trace (model rest) b Kernels.candidate.surfaceBody seed right
  same : ∀ i, i<20480 → left.mem "out" i=right.mem "out" i
  oldFrame : ∀ q i, FrameOutside originalWrites q i → left.mem q i=seed.mem q i
  newFrame : ∀ q i, FrameOutside candidateWrites q i → right.mem q i=seed.mem q i

theorem execute (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (seed : State Word)
    (admitted : ∀ i, i<320 → 0 ≤ (seed.mem "parameter1" i).read .int) :
    ∃ left right, FullRun rest b seed left right := by
  obtain ⟨ref⟩ := referenceExists rest b fit seed
  obtain ⟨s,t,fr,base⟩ := candidate_prelude rest b fit seed ref
  obtain ⟨s0,t0,part0,fr0,r0⟩ := chunk0 rest b fit seed s ref base admitted
  obtain ⟨s1,t1,part1,fr1,r1⟩ := chunk1 rest b fit seed s0 ref r0 admitted part0
  obtain ⟨s2,t2,part2,fr2,r2⟩ := chunk2 rest b fit seed s1 ref r1 admitted part1
  obtain ⟨s3,t3,part3,fr3,_⟩ := chunk3 rest b fit seed s2 ref r2 admitted part2
  obtain ⟨right,last⟩ := stepCandidate160 rest b fit s3
  have oldOut : ref.s33=(runOriginal33 rest 20480 ref.s32).val :=
    resultOfRun ref.step33 (by rw [←widthOriginal33_exact]; exact (runOriginal33 rest 20480 ref.s32).property)
  have newOut : right=(runCandidate160 rest 20480 s3).val :=
    resultOfRun last (by rw [←widthCandidate160_exact]; exact (runCandidate160 rest 20480 s3).property)
  refine ⟨ref.s33,right,referenceTrace ref,?_,?_,referenceFrame ref,?_⟩
  · rw [candidate_source]
    simpa only [List.append_assoc] using t.concat (t0.concat (t1.concat (t2.concat (t3.concat last.trace))))
  · intro i bound
    rw [oldOut,newOut]
    exact before33_160 rest 20480 20480 ref.s32 s3 i bound bound bound part3
  · intro q i away
    have a : FrameOutside preludeWrites q i := by
      intro p mem
      exact away p (by simp only [candidateWrites,List.mem_append]; tauto)
    have b0 : FrameOutside writes0 q i := by
      intro p mem
      exact away p (by simp only [candidateWrites,List.mem_append]; tauto)
    have b1 : FrameOutside writes1 q i := by
      intro p mem
      exact away p (by simp only [candidateWrites,List.mem_append]; tauto)
    have b2 : FrameOutside writes2 q i := by
      intro p mem
      exact away p (by simp only [candidateWrites,List.mem_append]; tauto)
    have b3 : FrameOutside writes3 q i := by
      intro p mem
      exact away p (by simp only [candidateWrites,List.mem_append]; tauto)
    have final : q ≠ "out" ∨ 20480 ≤ i := away ("out",20480) (by decide)
    rw [last.frame q i final, fr3 q i b3, fr2 q i b2, fr1 q i b1, fr0 q i b0, fr q i a]

#axiomsClean execute
end
end VeriTile.Triton.FP.ChunkedLM.DX
