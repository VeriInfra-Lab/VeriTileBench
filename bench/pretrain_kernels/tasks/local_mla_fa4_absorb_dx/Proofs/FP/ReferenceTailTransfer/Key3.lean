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

private def ports532 : List RegionName := ["vdiv", "vmul_33"]

private theorem capacity532 (r : RegionName) (used : r ∈ ports532) :
    oldBounds r = newBounds r := by
  have checked : ports532.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound532 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 532 5) := by
  prove_bound_transfer capacity532

private theorem source532 : slice oldProgram 532 5 = slice newProgram 532 5 := rfl

theorem at532 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 532 5) s t) :
    Trace M newBounds (slice newProgram 532 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound532 M) s ran.safe⟩ source532

#axiomsClean at532

private def ports537 : List RegionName := ["vpow_4", "vto_copy_18"]

private theorem capacity537 (r : RegionName) (used : r ∈ ports537) :
    oldBounds r = newBounds r := by
  have checked : ports537.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound537 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 537 5) := by
  prove_bound_transfer capacity537

private theorem source537 : slice oldProgram 537 5 = slice newProgram 537 5 := rfl

theorem at537 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 537 5) s t) :
    Trace M newBounds (slice newProgram 537 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound537 M) s ran.safe⟩ source537

#axiomsClean at537

private def ports542 : List RegionName := ["vmul_34", "vpow_4"]

private theorem capacity542 (r : RegionName) (used : r ∈ ports542) :
    oldBounds r = newBounds r := by
  have checked : ports542.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound542 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 542 5) := by
  prove_bound_transfer capacity542

private theorem source542 : slice oldProgram 542 5 = slice newProgram 542 5 := rfl

theorem at542 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 542 5) s t) :
    Trace M newBounds (slice newProgram 542 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound542 M) s ran.safe⟩ source542

#axiomsClean at542

private def ports547 : List RegionName := ["vdiv", "vmul_34", "vmul_35"]

private theorem capacity547 (r : RegionName) (used : r ∈ ports547) :
    oldBounds r = newBounds r := by
  have checked : ports547.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound547 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 547 5) := by
  prove_bound_transfer capacity547

private theorem source547 : slice oldProgram 547 5 = slice newProgram 547 5 := rfl

theorem at547 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 547 5) s t) :
    Trace M newBounds (slice newProgram 547 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound547 M) s ran.safe⟩ source547

#axiomsClean at547

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
