import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.RotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AngleTrace
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8500000
attribute [local irreducible] Transfers
private abbrev donor := local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev targetBody := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev old := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev formal := local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private def regions : List RegionName := (["candidate_vadd_4", "candidate_vcos_2", "candidate_vcos_3", "candidate_vmm_1", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_20", "candidate_vneg", "candidate_vsin_2", "candidate_vsin_3", "candidate_vstack", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27"] : List String).map (fun x => ⟨x⟩)
private theorem cap (r : RegionName) (h : r ∈ regions) : old r = formal r := by
  have tested : regions.all (fun p => decide (old p = formal p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r h)
private theorem leaves211 (M : Algebra Word) : Transfers M old formal ((donor.drop 211).take 15) := by
  prove_bound_transfer cap
private theorem leaves226 (M : Algebra Word) : Transfers M old formal ((donor.drop 226).take 15) := by
  prove_bound_transfer cap
private theorem leaves241 (M : Algebra Word) : Transfers M old formal ((donor.drop 241).take 15) := by
  prove_bound_transfer cap
private theorem query_parts : (donor.drop 211).take 15 ++ ((donor.drop 226).take 15 ++ ((donor.drop 241).take 15)) = (donor.drop 211).take 45 := rfl
theorem query {M : Algebra Word} {s t : State Word} (work : Trace M old ((donor.drop 211).take 45) s t) : Trace M formal ((targetBody.drop 211).take 45) s t := by
  have bounded : Transfers M old formal ((donor.drop 211).take 45) := query_parts ▸ (append (leaves211 M) (append (leaves226 M) (leaves241 M)))
  have same : (donor.drop 211).take 45 = (targetBody.drop 211).take 45 := rfl
  exact same ▸ (show Trace M formal ((donor.drop 211).take 45) s t from ⟨work.ran, trace M old formal _ bounded s work.safe⟩)
private theorem leaves256 (M : Algebra Word) : Transfers M old formal ((donor.drop 256).take 15) := by
  prove_bound_transfer cap
private theorem leaves271 (M : Algebra Word) : Transfers M old formal ((donor.drop 271).take 5) := by
  prove_bound_transfer cap
private theorem key_parts : (donor.drop 256).take 15 ++ ((donor.drop 271).take 5) = (donor.drop 256).take 20 := rfl
theorem key {M : Algebra Word} {s t : State Word} (work : Trace M old ((donor.drop 256).take 20) s t) : Trace M formal ((targetBody.drop 256).take 20) s t := by
  have bounded : Transfers M old formal ((donor.drop 256).take 20) := key_parts ▸ (append (leaves256 M) (leaves271 M))
  have same : (donor.drop 256).take 20 = (targetBody.drop 256).take 20 := rfl
  exact same ▸ (show Trace M formal ((donor.drop 256).take 20) s t from ⟨work.ran, trace M old formal _ bounded s work.safe⟩)
#axiomsClean query
#axiomsClean key
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AngleTrace
