import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverse.Last
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverse.Middle
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverse.First

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateAdjoints

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation (machine)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateReverseCommon (Inputs chunk bounds keep_phase)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 17500000

structure Result (s : State Word) : Prop where
  value : MemoryAs s "candidate_vadd_12" 262144 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vadd_13" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vadd_14" 262144 (fun _ => bf plus16)

private theorem layout : chunk 502 66 ++ (chunk 568 81 ++ chunk 649 81) = chunk 502 228 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (machine rest) bounds (chunk 502 228) s t ∧ Result t := by
  obtain ⟨a, last, x, y, z⟩ := CandidateReverse.Last.execute rest s data.last data.upstream data.baseValues
  obtain ⟨b, middle, u, v, w⟩ := CandidateReverse.Middle.execute rest a
    (keep_phase last (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) data.middle)
    (keep last (by decide +kernel) data.upstream) (keep last (by decide +kernel) data.baseValues) x y z
  have through := last.concat middle
  obtain ⟨t, first, dv, dk, dq⟩ := CandidateReverse.First.execute rest b
    (keep_phase through (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) data.first)
    (keep through (by decide +kernel) data.upstream) (keep through (by decide +kernel) data.baseValues) u v w
  exact ⟨t, pin (last.concat (middle.concat first)) layout, ⟨dv, dk, dq⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateAdjoints
