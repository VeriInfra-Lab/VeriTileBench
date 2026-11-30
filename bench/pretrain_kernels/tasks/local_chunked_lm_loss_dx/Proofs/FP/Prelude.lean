import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Reference
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Bookend0_0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Bookend1_1
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Bookend2_2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.UpstreamOriginal10
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.UpstreamCandidate3
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate0Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate1Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate2Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate3Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

def upstreamWord (rest : Algebra Word) (seed : State Word) : Cell Word :=
  Cell.mk .real ((model rest).cast (some .fp32) .bf16 .real ((seed.mem "input1" 0).read .bf16))

structure ChunkInputs {rest : Algebra Word} {b : RegionName → Nat} {seed : State Word}
    (ref : Reference rest b seed) (s : State Word) : Prop where
  matrix : ∀ i, seed.mem "input0" i = s.mem "input0" i
  labels : ∀ i, seed.mem "parameter1" i = s.mem "parameter1" i
  weights : Corresponds ref.s0 s "vmul" "candidate_vmul" 0 65536
  mask : Corresponds ref.s2 s "vto_copy" "candidate_vto_copy" 0 320
  upstream : s.mem "candidate_vto_copy_5" 0 = upstreamWord rest seed

theorem reference_upstream {rest : Algebra Word} {b : RegionName → Nat} {seed : State Word}
    (ref : Reference rest b seed) :
    ref.s10.mem "vto_copy_2" 0 = upstreamWord rest seed := by
  have exactRun : ref.s10 = (runOriginal10 rest 1 ref.s9).val :=
    resultOfRun ref.step10 (by rw [←widthOriginal10_exact]; exact (runOriginal10 rest 1 ref.s9).property)
  rw [exactRun,upstreamOriginal10,upstreamWord]
  rw [ref.step9.frame "input1" 0 (Or.inl (by decide)),
    ref.step8.frame "input1" 0 (Or.inl (by decide)),
    ref.step7.frame "input1" 0 (Or.inl (by decide)),
    ref.step6.frame "input1" 0 (Or.inl (by decide)),
    ref.step5.frame "input1" 0 (Or.inl (by decide)),
    ref.step4.frame "input1" 0 (Or.inl (by decide)),
    ref.step3.frame "input1" 0 (Or.inl (by decide)),
    ref.step2.frame "input1" 0 (Or.inl (by decide)),
    ref.step1.frame "input1" 0 (Or.inl (by decide)),
    ref.step0.frame "input1" 0 (Or.inl (by decide))]

def preludeWrites : List (RegionName × Nat) := [
  (("candidate_vmul":RegionName),65536),("candidate_vgt",320),
  ("candidate_vto_copy",320),("candidate_vto_copy_5",1)]

theorem candidate_prelude (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (seed : State Word) (ref : Reference rest b seed) :
    ∃ s, Trace (model rest) b (candidate0.surfaceBody ++ candidate1.surfaceBody ++
      candidate2.surfaceBody ++ candidate3.surfaceBody) seed s ∧
      (∀ r i, FrameOutside preludeWrites r i → s.mem r i = seed.mem r i) ∧
      ChunkInputs ref s := by
  have reads0 : Corresponds seed seed "parameter0" "parameter0" 0 65536 := by
    intro a inside
    simp only [Nat.zero_add]
  obtain ⟨s0,t0⟩ := stepCandidate0 rest b fit seed
  have old0 : ref.s0=(runOriginal0 rest 65536 seed).val :=
    resultOfRun ref.step0 (by rw [←widthOriginal0_exact]; exact (runOriginal0 rest 65536 seed).property)
  have current0 : s0=(runCandidate0 rest 65536 seed).val :=
    resultOfRun t0 (by rw [←widthCandidate0_exact]; exact (runCandidate0 rest 65536 seed).property)
  have same0 : Corresponds ref.s0 s0 "vmul" "candidate_vmul" 0 65536 := by
    intro a inside
    simp only [Nat.zero_add]
    rw [old0,current0]
    exact before0_0 rest 65536 65536 seed seed a inside inside inside reads0
  have reads1 : Corresponds ref.s0 s0 "parameter2" "parameter2" 0 320 := by
    intro a inside
    simp only [Nat.zero_add]
    rw [ref.step0.frame "parameter2" a (Or.inl (by decide)),t0.frame "parameter2" a (Or.inl (by decide))]
  obtain ⟨s1,t1⟩ := stepCandidate1 rest b fit s0
  have old1 : ref.s1=(runOriginal1 rest 320 ref.s0).val :=
    resultOfRun ref.step1 (by rw [←widthOriginal1_exact]; exact (runOriginal1 rest 320 ref.s0).property)
  have current1 : s1=(runCandidate1 rest 320 s0).val :=
    resultOfRun t1 (by rw [←widthCandidate1_exact]; exact (runCandidate1 rest 320 s0).property)
  have same1 : Corresponds ref.s1 s1 "vgt" "candidate_vgt" 0 320 := by
    intro a inside
    simp only [Nat.zero_add]
    rw [old1,current1]
    exact before1_1 rest 320 320 ref.s0 s0 a inside inside inside reads1
  have reads2 : Corresponds ref.s1 s1 "vgt" "candidate_vgt" 0 320 := by
    intro a inside
    exact same1 a inside
  obtain ⟨s2,t2⟩ := stepCandidate2 rest b fit s1
  have old2 : ref.s2=(runOriginal2 rest 320 ref.s1).val :=
    resultOfRun ref.step2 (by rw [←widthOriginal2_exact]; exact (runOriginal2 rest 320 ref.s1).property)
  have current2 : s2=(runCandidate2 rest 320 s1).val :=
    resultOfRun t2 (by rw [←widthCandidate2_exact]; exact (runCandidate2 rest 320 s1).property)
  have same2 : Corresponds ref.s2 s2 "vto_copy" "candidate_vto_copy" 0 320 := by
    intro a inside
    simp only [Nat.zero_add]
    rw [old2,current2]
    exact before2_2 rest 320 320 ref.s1 s1 a inside inside inside reads2
  obtain ⟨s3,t3⟩ := stepCandidate3 rest b fit s2
  have finalRun : s3=(runCandidate3 rest 1 s2).val :=
    resultOfRun t3 (by rw [←widthCandidate3_exact]; exact (runCandidate3 rest 1 s2).property)
  have outside : ∀ r i, FrameOutside preludeWrites r i → s3.mem r i=seed.mem r i := by
    intro r i away
    rw [t3.frame r i (away ("candidate_vto_copy_5",1) (by decide)),
      t2.frame r i (away ("candidate_vto_copy",320) (by decide)),
      t1.frame r i (away ("candidate_vgt",320) (by decide)),
      t0.frame r i (away ("candidate_vmul",65536) (by decide))]
  refine ⟨s3,t0.trace.concat (t1.trace.concat (t2.trace.concat t3.trace)),outside,?_⟩
  constructor
  · intro i
    exact (outside "input0" i (by simp [FrameOutside,preludeWrites])).symm
  · intro i
    exact (outside "parameter1" i (by simp [FrameOutside,preludeWrites])).symm
  · intro i inside
    rw [t3.frame "candidate_vmul" i (Or.inl (by decide)),
      t2.frame "candidate_vmul" i (Or.inl (by decide)),
      t1.frame "candidate_vmul" i (Or.inl (by decide))]
    exact same0 i inside
  · intro i inside
    rw [t3.frame "candidate_vto_copy" i (Or.inl (by decide))]
    exact same2 i inside
  · rw [finalRun,upstreamCandidate3,upstreamWord]
    rw [t2.frame "input1" 0 (Or.inl (by decide)),
      t1.frame "input1" 0 (Or.inl (by decide)),
      t0.frame "input1" 0 (Or.inl (by decide))]

#axiomsClean reference_upstream
#axiomsClean candidate_prelude
end
end VeriTile.Triton.FP.ChunkedLM.DX
