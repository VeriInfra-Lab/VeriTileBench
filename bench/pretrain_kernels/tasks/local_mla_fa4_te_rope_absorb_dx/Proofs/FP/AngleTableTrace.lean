import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.AngleTrace

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AngleTableTrace
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 7200000
attribute [local irreducible] Transfers
private abbrev body := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev old := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev caps := local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private def ports : List RegionName :=
  ["candidate_vdiv_2", "candidate_vmul_17", "candidate_vmul_18", "candidate_vpow_5", "candidate_vreciprocal_2"]
private theorem cap (r : RegionName) (h : r ∈ ports) : old r = caps r := by
  have correct : ports.all (fun p => decide (old p = caps p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp correct r h)

theorem transfer {M : Algebra Word} {s t : State Word}
    (ran : Trace M old ((body.drop 186).take 25) s t) :
    Trace M caps ((body.drop 186).take 25) s t := by
  have front : Transfers M old caps ((body.drop 186).take 15) := by prove_bound_transfer cap
  have back : Transfers M old caps ((body.drop 201).take 10) := by prove_bound_transfer cap
  have space := append front back
  have parts : (body.drop 186).take 15 ++ (body.drop 201).take 10 = (body.drop 186).take 25 := rfl
  exact ⟨ran.ran, trace M old caps _ (parts ▸ space) s ran.safe⟩
#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AngleTableTrace
