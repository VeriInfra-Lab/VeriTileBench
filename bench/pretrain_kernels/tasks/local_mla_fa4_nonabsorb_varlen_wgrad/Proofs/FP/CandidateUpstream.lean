import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateUpstreamSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateUpstream

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateUpstream

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 2300000

theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((Kernels.candidate.surfaceBody.drop 494).take 8) s t ∧
      MemoryAs t "candidate_vmm_4" 131072 (fun _ => bf plus16) := by
  let n := CandidateUpstreamSource.names
  have g : n.regions "input1" = "input1" := by decide +kernel
  have w : n.regions "candidate_vto_copy_6" = "candidate_vto_copy_6" := by decide +kernel
  have out : n.regions "candidate_vmm_10" = "candidate_vmm_4" := by decide +kernel
  obtain ⟨t, run, observed⟩ := local_mla_fa4_absorb_varlen_dx.CandidateUpstream.execute rest (relabel n.symm s)
    (source_memory (names := n) g gradient) (source_memory (names := n) w weight)
  exact ⟨relabel n t, CandidateUpstreamSource.Slice.execute (backend rest) s t run,
    target_memory (names := n) out observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateUpstream
