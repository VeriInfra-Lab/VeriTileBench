import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
attribute [local irreducible] Transfers

private abbrev oldProgram := local_mla_fa4_hd256_absorb_dx.Kernels.original.surfaceBody
private abbrev newProgram := Kernels.original.surfaceBody
private abbrev oldBounds := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
private abbrev newBounds := WitnessBounds.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports583 : List RegionName := ["vmm_8", "vto_copy_26"]

private theorem capacity583 (r : RegionName) (used : r ∈ ports583) :
    oldBounds r = newBounds r := by
  have checked : ports583.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound583 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 583 5) := by
  prove_bound_transfer capacity583

private theorem source583 : slice oldProgram 583 5 = slice newProgram 583 5 := rfl

theorem at583 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 583 5) s t) :
    Trace M newBounds (slice newProgram 583 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound583 M) s ran.safe⟩ source583

#axiomsClean at583

private def ports588 : List RegionName := ["vmul_36", "vto_copy_1", "vto_copy_26"]

private theorem capacity588 (r : RegionName) (used : r ∈ ports588) :
    oldBounds r = newBounds r := by
  have checked : ports588.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound588 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 588 5) := by
  prove_bound_transfer capacity588

private theorem source588 : slice oldProgram 588 5 = slice newProgram 588 5 := rfl

theorem at588 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 588 5) s t) :
    Trace M newBounds (slice newProgram 588 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound588 M) s ran.safe⟩ source588

#axiomsClean at588

private def ports593 : List RegionName := ["vmul_36", "vmul_37", "vto_copy_16"]

private theorem capacity593 (r : RegionName) (used : r ∈ ports593) :
    oldBounds r = newBounds r := by
  have checked : ports593.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound593 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 593 5) := by
  prove_bound_transfer capacity593

private theorem source593 : slice oldProgram 593 5 = slice newProgram 593 5 := rfl

theorem at593 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 593 5) s t) :
    Trace M newBounds (slice newProgram 593 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound593 M) s ran.safe⟩ source593

#axiomsClean at593

private def ports598 : List RegionName := ["vmul_36", "vmul_38", "vrsqrt"]

private theorem capacity598 (r : RegionName) (used : r ∈ ports598) :
    oldBounds r = newBounds r := by
  have checked : ports598.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound598 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 598 5) := by
  prove_bound_transfer capacity598

private theorem source598 : slice oldProgram 598 5 = slice newProgram 598 5 := rfl

theorem at598 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 598 5) s t) :
    Trace M newBounds (slice newProgram 598 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound598 M) s ran.safe⟩ source598

#axiomsClean at598

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
