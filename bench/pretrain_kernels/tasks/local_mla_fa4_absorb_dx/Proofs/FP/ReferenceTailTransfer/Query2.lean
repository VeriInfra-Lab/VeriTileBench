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

private def ports603 : List RegionName := ["vmul_37", "vsum_3"]

private theorem capacity603 (r : RegionName) (used : r ∈ ports603) :
    oldBounds r = newBounds r := by
  have checked : ports603.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound603 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 603 6) := by
  prove_bound_transfer capacity603

private theorem source603 : slice oldProgram 603 6 = slice newProgram 603 6 := rfl

theorem at603 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 603 6) s t) :
    Trace M newBounds (slice newProgram 603 6) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound603 M) s ran.safe⟩ source603

#axiomsClean at603

private def ports609 : List RegionName := ["vpow_5", "vrsqrt"]

private theorem capacity609 (r : RegionName) (used : r ∈ ports609) :
    oldBounds r = newBounds r := by
  have checked : ports609.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound609 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 609 5) := by
  prove_bound_transfer capacity609

private theorem source609 : slice oldProgram 609 5 = slice newProgram 609 5 := rfl

theorem at609 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 609 5) s t) :
    Trace M newBounds (slice newProgram 609 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound609 M) s ran.safe⟩ source609

#axiomsClean at609

private def ports614 : List RegionName := ["vmul_39", "vsum_3"]

private theorem capacity614 (r : RegionName) (used : r ∈ ports614) :
    oldBounds r = newBounds r := by
  have checked : ports614.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound614 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 614 5) := by
  prove_bound_transfer capacity614

private theorem source614 : slice oldProgram 614 5 = slice newProgram 614 5 := rfl

theorem at614 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 614 5) s t) :
    Trace M newBounds (slice newProgram 614 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound614 M) s ran.safe⟩ source614

#axiomsClean at614

private def ports619 : List RegionName := ["vmul_39", "vmul_40", "vpow_5"]

private theorem capacity619 (r : RegionName) (used : r ∈ ports619) :
    oldBounds r = newBounds r := by
  have checked : ports619.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound619 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 619 5) := by
  prove_bound_transfer capacity619

private theorem source619 : slice oldProgram 619 5 = slice newProgram 619 5 := rfl

theorem at619 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 619 5) s t) :
    Trace M newBounds (slice newProgram 619 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound619 M) s ran.safe⟩ source619

#axiomsClean at619

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
