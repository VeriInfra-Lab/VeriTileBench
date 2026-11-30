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

private def ports393 : List RegionName := ["vadd_7", "vmul_22", "vmul_23"]

private theorem capacity393 (r : RegionName) (used : r ∈ ports393) :
    oldBounds r = newBounds r := by
  have checked : ports393.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound393 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 393 5) := by
  prove_bound_transfer capacity393

private theorem source393 : slice oldProgram 393 5 = slice newProgram 393 5 := rfl

theorem at393 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 393 5) s t) :
    Trace M newBounds (slice newProgram 393 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound393 M) s ran.safe⟩ source393

#axiomsClean at393

private def ports398 : List RegionName := ["vmul_24", "vsum_1"]

private theorem capacity398 (r : RegionName) (used : r ∈ ports398) :
    oldBounds r = newBounds r := by
  have checked : ports398.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound398 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 398 5) := by
  prove_bound_transfer capacity398

private theorem source398 : slice oldProgram 398 5 = slice newProgram 398 5 := rfl

theorem at398 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 398 5) s t) :
    Trace M newBounds (slice newProgram 398 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound398 M) s ran.safe⟩ source398

#axiomsClean at398

private def ports403 : List RegionName := ["vadd_8", "vmul_21", "vmul_24"]

private theorem capacity403 (r : RegionName) (used : r ∈ ports403) :
    oldBounds r = newBounds r := by
  have checked : ports403.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound403 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 403 5) := by
  prove_bound_transfer capacity403

private theorem source403 : slice oldProgram 403 5 = slice newProgram 403 5 := rfl

theorem at403 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 403 5) s t) :
    Trace M newBounds (slice newProgram 403 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound403 M) s ran.safe⟩ source403

#axiomsClean at403

private def ports423 : List RegionName := ["vmul_27", "vneg_1"]

private theorem capacity423 (r : RegionName) (used : r ∈ ports423) :
    oldBounds r = newBounds r := by
  have checked : ports423.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound423 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 423 5) := by
  prove_bound_transfer capacity423

private theorem source423 : slice oldProgram 423 5 = slice newProgram 423 5 := rfl

theorem at423 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 423 5) s t) :
    Trace M newBounds (slice newProgram 423 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound423 M) s ran.safe⟩ source423

#axiomsClean at423

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
