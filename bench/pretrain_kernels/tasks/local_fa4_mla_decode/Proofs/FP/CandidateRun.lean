import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateLogits
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateProbability
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch1Block0
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch1Block1
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch2Block0
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch2Block1
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch3Block0
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateBatch3Block1
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate60Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate61Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Outputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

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

theorem candidate_run (rest : Algebra Word)
    (b : RegionName→Nat) (fit : Fits b) (s : State Word) (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fa4_mla_decode.Kernels.candidate.surfaceBody s t ∧ t.mem "out" 0=bf16Cell plus16 := by
  obtain ⟨s5,t0,a,c,zero5⟩ := candidate_prefix rest b fit s selected
  obtain ⟨s11,t6,logits,zero11⟩ := candidate_logits rest b fit s5 a c zero5
  obtain ⟨s14,t12,wrote⟩ := candidate_probabilities rest b fit s11 logits zero11
  obtain ⟨s21,t15,f21⟩ := candidate_batch1_block0 rest b fit s14
  obtain ⟨s29,t22,f29⟩ := candidate_batch1_block1 rest b fit s21
  obtain ⟨s36,t30,f36⟩ := candidate_batch2_block0 rest b fit s29
  obtain ⟨s44,t37,f44⟩ := candidate_batch2_block1 rest b fit s36
  obtain ⟨s51,t45,f51⟩ := candidate_batch3_block0 rest b fit s44
  obtain ⟨s59,t52,f59⟩ := candidate_batch3_block1 rest b fit s51
  have held : s59.mem "candidate_vmm" 0=bf16Cell plus16 := by
    rw [f59,f51,f44,f36,f29,f21,wrote]
  obtain ⟨s60,t60⟩ := stepCandidate60 rest b fit s59
  have actual60 : s60=(runCandidate60 rest 16384 s59).val :=
    resultOfRun t60 (by rw [←widthCandidate60_exact]; exact (runCandidate60 rest 16384 s59).property)
  obtain ⟨s61,t61⟩ := stepCandidate61 rest b fit s60
  have actual61 : s61=(runCandidate61 rest 16384 s60).val :=
    resultOfRun t61 (by rw [←widthCandidate61_exact]; exact (runCandidate61 rest 16384 s60).property)
  have concatenated : s60.mem "candidate_vcat" 0=bf16Cell plus16 := by
    rw [actual60]
    exact candidate_concat0 rest 16384 s59 held (by decide)
  refine ⟨s61,?_,?_⟩
  · rw [candidate_source]
    simpa only [List.append_assoc] using
      t0.concat (t6.concat (t12.concat (t15.concat (t22.concat (t30.concat (t37.concat (t45.concat (t52.concat (t60.trace.concat (t61.trace))))))))))
  · rw [actual61]
    exact candidate_output0 rest 16384 s60 concatenated (by decide)

#axiomsClean candidate_run
end
end VeriTile.Triton.FP.FA4MLA.Decode
