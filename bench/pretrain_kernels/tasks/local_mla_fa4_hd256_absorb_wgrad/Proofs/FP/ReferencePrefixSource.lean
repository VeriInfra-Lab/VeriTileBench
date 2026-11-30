import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferencePrefixSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6", "vadd",
   "vadd_1", "vmul", "vmul_1", "vmul_2",
   "vmul_3", "vmul_4", "vmul_5", "vmul_6",
   "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3",
   "vto_copy_4", "vto_copy_6"]

private theorem access_capacity (port : RegionName) (seen : port ∈ ports) :
    former port = limits port := by
  have checked : ports.all (fun r => decide (former r = limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked port seen)

private theorem first_bound (M : Algebra Word) :
    Transfers M former limits (donor.take 25) := by
  prove_bound_transfer access_capacity

private theorem middle_bound (M : Algebra Word) :
    Transfers M former limits ((donor.drop 25).take 25) := by
  prove_bound_transfer access_capacity

private theorem last_bound (M : Algebra Word) :
    Transfers M former limits ((donor.drop 50).take 20) := by
  prove_bound_transfer access_capacity

private theorem donor_partition :
    donor.take 25 ++ ((donor.drop 25).take 25 ++ (donor.drop 50).take 20) = donor.take 70 := rfl

private theorem source : donor.take 70 = target.take 70 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (M : Algebra Word) (s t : State Word)
    (old : Trace M former (donor.take 70) s t) :
    Trace M limits (target.take 70) s t := by
  have allAccesses : Transfers M former limits (donor.take 70) :=
    donor_partition ▸ append (first_bound M) (append (middle_bound M) (last_bound M))
  exact pin ⟨old.ran, trace M former limits _ allAccesses s old.safe⟩ source

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferencePrefixSource
