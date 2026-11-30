import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointMatrix.HeadKeys
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedCandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateSource.Absorb
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAbsorbedQuery

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.AbsorbedProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev limits := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds
private abbrev fwd := local_mla_fa4_absorb_varlen_fwd.CandidateSource.targetBody
private abbrev bounds := local_mla_fa4_absorb_varlen_fwd.CandidateSource.limits
private abbrev rename := local_mla_fa4_absorb_varlen_fwd.CandidateSource.names

abbrev chunk := (local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate.surfaceBody.drop 320).take 4

abbrev Absorbed (s : State Word) :=
  MemoryAs s "candidate_vbmm" 524288 CandidateAbsorbedQuery.outputWord

private def ports : List RegionName := ["candidate_vmm_1", "candidate_vto_copy_5", "candidate_vbmm"]

private theorem port_sizes (r : RegionName) (used : r ∈ ports) : bounds r = limits r := by
  have h : ports.all (fun r => decide (bounds r = limits r)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ used)

private theorem safety (M : Algebra Word) : Transfers M bounds limits ((fwd.drop 320).take 4) := by
  prove_bound_transfer port_sizes

private theorem source : (fwd.drop 320).take 4 = chunk := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i =>
      VeriTile.Triton.FP.NonAbsorbWideScore.bf
        (VeriTile.Triton.FP.NonAbsorbWideScore.headLane Bool.true (decide (i % 192 = 0)))))
    (keys : local_mla_fa4_absorb_varlen_dx.AdjointMatrix.HeadKeys.Coefficients s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Absorbed t := by
  obtain ⟨u, ran, output, _⟩ := CandidateAbsorbedQuery.execute (primitive rest) Bool.false
    local_mla_fa4_absorb_varlen_fwd.CandidateSource.former (relabel rename.symm s)
    (source_memory (names := rename) rfl query) (source_memory (names := rename) rfl keys)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let t := relabel rename u
  have before := local_mla_fa4_absorb_varlen_fwd.CandidateSource.Absorb.transport (backend rest) s u ran
  have check : Trace (backend rest) limits ((fwd.drop 320).take 4) s t :=
    ⟨before.ran, trace (backend rest) bounds limits _ (safety (backend rest)) s before.safe⟩
  exact ⟨t, source ▸ check, target_memory (names := rename) rfl output⟩

#axiomsClean safety
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.AbsorbedProjection
