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

private def ports552 : List RegionName := ["vadd_13", "vmul_31", "vmul_35"]

private theorem capacity552 (r : RegionName) (used : r ∈ ports552) :
    oldBounds r = newBounds r := by
  have checked : ports552.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound552 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 552 5) := by
  prove_bound_transfer capacity552

private theorem source552 : slice oldProgram 552 5 = slice newProgram 552 5 := rfl

theorem at552 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 552 5) s t) :
    Trace M newBounds (slice newProgram 552 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound552 M) s ran.safe⟩ source552

#axiomsClean at552

private def ports557 : List RegionName := ["vadd_13", "vto_copy_25"]

private theorem capacity557 (r : RegionName) (used : r ∈ ports557) :
    oldBounds r = newBounds r := by
  have checked : ports557.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound557 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 557 5) := by
  prove_bound_transfer capacity557

private theorem source557 : slice oldProgram 557 5 = slice newProgram 557 5 := rfl

theorem at557 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 557 5) s t) :
    Trace M newBounds (slice newProgram 557 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound557 M) s ran.safe⟩ source557

#axiomsClean at557

private def ports562 : List RegionName := ["vadd_11", "vcat_6", "vto_copy_25"]

private theorem capacity562 (r : RegionName) (used : r ∈ ports562) :
    oldBounds r = newBounds r := by
  have checked : ports562.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound562 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 562 5) := by
  prove_bound_transfer capacity562

private theorem source562 : slice oldProgram 562 5 = slice newProgram 562 5 := rfl

theorem at562 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 562 5) s t) :
    Trace M newBounds (slice newProgram 562 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound562 M) s ran.safe⟩ source562

#axiomsClean at562

private def ports567 : List RegionName := ["vcat_6", "vmm_7", "vto_copy_3"]

private theorem capacity567 (r : RegionName) (used : r ∈ ports567) :
    oldBounds r = newBounds r := by
  have checked : ports567.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound567 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 567 8) := by
  prove_bound_transfer capacity567

private theorem source567 : slice oldProgram 567 8 = slice newProgram 567 8 := rfl

theorem at567 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 567 8) s t) :
    Trace M newBounds (slice newProgram 567 8) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound567 M) s ran.safe⟩ source567

#axiomsClean at567

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
