import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseCommon
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateFirstSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateQueryGradient.First
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverse.FirstDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterV2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.AddV2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.TransposeK2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterK2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.AddK2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.NarrowQ2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterQ2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.AddQ2

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.First

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation (machine)
open CandidateReverseCommon (Data Upstream Values to_donor keep_wide chunk bounds body)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 13500000

private theorem extend (first count : Nat) :
    chunk 649 first ++ chunk (649 + first) count = chunk 649 (first + count) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Data .first s)
    (gradient : Upstream s) (baseValues : Values s)
    (prev0 : MemoryAs s "candidate_vadd_9" 262144 (fun _ => bf plus16))
    (prev1 : MemoryAs s "candidate_vadd_10" 262144 (fun _ => bf plus16))
    (prev2 : MemoryAs s "candidate_vadd_11" 262144 (fun _ => bf plus16))
    : ∃ t, Trace (machine rest) bounds (chunk 649 81) s t ∧
      MemoryAs t "candidate_vadd_12" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_13" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_14" 262144 (fun _ => bf plus16) := by
  let names := CandidateFirstSource.names
  obtain ⟨a, old, v, k, p⟩ := FirstDonor.execute rest (relabel names.symm s)
    (to_donor (n := names) .first input
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (source_memory (names := names) (by decide +kernel) gradient)
    (source_memory (names := names) (by decide +kernel) baseValues)
  let staged := relabel names a
  have step0 := CandidateFirstSource.Block.transport (machine rest) s a old
  have dv := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vbmm_14" = "candidate_vbmm_16") v
  have dk := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vbmm_16" = "candidate_vbmm_18") k
  have dp := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vmul_26" = "candidate_vmul_26") p
  obtain ⟨b, step1, dq⟩ := CandidateQueryGradient.First.execute rest staged dp
    (keep_wide step0 (by decide +kernel) input.wideKey)
  have run1 := pin (step0.concat step1) (extend 37 4)
  obtain ⟨state2, step2, value2⟩ := CandidatePointwise.ScatterV2.execute rest b
    (keep step1 (by decide +kernel) dv)
  have run2 := pin (run1.concat step2) (extend 41 5)
  obtain ⟨state3, step3, value3⟩ := CandidatePointwise.AddV2.execute rest state2
    (keep (step0.concat (step1.concat step2)) (by decide +kernel) prev0) value2
  have run3 := pin (run2.concat step3) (extend 46 5)
  obtain ⟨state4, step4, value4⟩ := CandidatePointwise.TransposeK2.execute rest state3
    (keep (step1.concat (step2.concat step3)) (by decide +kernel) dk)
  have run4 := pin (run3.concat step4) (extend 51 5)
  obtain ⟨state5, step5, value5⟩ := CandidatePointwise.ScatterK2.execute rest state4
    value4
  have run5 := pin (run4.concat step5) (extend 56 5)
  obtain ⟨state6, step6, value6⟩ := CandidatePointwise.AddK2.execute rest state5
    (keep (step0.concat (step1.concat (step2.concat (step3.concat (step4.concat step5))))) (by decide +kernel) prev1) value5
  have run6 := pin (run5.concat step6) (extend 61 5)
  obtain ⟨state7, step7, value7⟩ := CandidatePointwise.NarrowQ2.execute rest state6
    (keep (step2.concat (step3.concat (step4.concat (step5.concat step6)))) (by decide +kernel) dq)
  have run7 := pin (run6.concat step7) (extend 66 5)
  obtain ⟨state8, step8, value8⟩ := CandidatePointwise.ScatterQ2.execute rest state7
    value7
  have run8 := pin (run7.concat step8) (extend 71 5)
  obtain ⟨state9, step9, value9⟩ := CandidatePointwise.AddQ2.execute rest state8
    (keep (step0.concat (step1.concat (step2.concat (step3.concat (step4.concat (step5.concat (step6.concat (step7.concat step8)))))))) (by decide +kernel) prev2) value8
  have run9 := pin (run8.concat step9) (extend 76 5)
  exact ⟨state9, run9, (keep (step4.concat (step5.concat (step6.concat (step7.concat (step8.concat step9))))) (by decide +kernel) value3), (keep (step7.concat (step8.concat step9)) (by decide +kernel) value6), value9⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.First
