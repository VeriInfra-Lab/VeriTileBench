import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseCommon
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateLastSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateQueryGradient.Last
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverse.LastDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterV0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.TransposeK0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterK0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.NarrowQ0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidatePointwise.ScatterQ0

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.Last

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
    chunk 502 first ++ chunk (502 + first) count = chunk 502 (first + count) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Data .last s)
    (gradient : Upstream s) (baseValues : Values s)
    : ∃ t, Trace (machine rest) bounds (chunk 502 66) s t ∧
      MemoryAs t "candidate_vslice_backward" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vslice_backward_1" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vslice_backward_2" 262144 (fun _ => bf plus16) := by
  let names := CandidateLastSource.names
  obtain ⟨a, old, v, k, p⟩ := LastDonor.execute rest (relabel names.symm s)
    (to_donor (n := names) .last input
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (source_memory (names := names) (by decide +kernel) gradient)
    (source_memory (names := names) (by decide +kernel) baseValues)
  let staged := relabel names a
  have step0 := CandidateLastSource.Block.transport (machine rest) s a old
  have dv := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vbmm_8" = "candidate_vbmm_8") v
  have dk := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vbmm_10" = "candidate_vbmm_10") k
  have dp := target_memory (names := names)
    (by decide +kernel : names.regions "candidate_vmul_24" = "candidate_vmul_24") p
  obtain ⟨b, step1, dq⟩ := CandidateQueryGradient.Last.execute rest staged dp
    (keep_wide step0 (by decide +kernel) input.wideKey)
  have run1 := pin (step0.concat step1) (extend 37 4)
  obtain ⟨state2, step2, value2⟩ := CandidatePointwise.ScatterV0.execute rest b
    (keep step1 (by decide +kernel) dv)
  have run2 := pin (run1.concat step2) (extend 41 5)
  obtain ⟨state3, step3, value3⟩ := CandidatePointwise.TransposeK0.execute rest state2
    (keep (step1.concat step2) (by decide +kernel) dk)
  have run3 := pin (run2.concat step3) (extend 46 5)
  obtain ⟨state4, step4, value4⟩ := CandidatePointwise.ScatterK0.execute rest state3
    value3
  have run4 := pin (run3.concat step4) (extend 51 5)
  obtain ⟨state5, step5, value5⟩ := CandidatePointwise.NarrowQ0.execute rest state4
    (keep (step2.concat (step3.concat step4)) (by decide +kernel) dq)
  have run5 := pin (run4.concat step5) (extend 56 5)
  obtain ⟨state6, step6, value6⟩ := CandidatePointwise.ScatterQ0.execute rest state5
    value5
  have run6 := pin (run5.concat step6) (extend 61 5)
  exact ⟨state6, run6, (keep (step3.concat (step4.concat (step5.concat step6))) (by decide +kernel) value2), (keep (step5.concat step6) (by decide +kernel) value4), value6⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.Last
