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

private def ports491 : List RegionName := ["vmm_6", "vto_copy_24"]

private theorem capacity491 (r : RegionName) (used : r ∈ ports491) :
    oldBounds r = newBounds r := by
  have checked : ports491.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound491 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 491 5) := by
  prove_bound_transfer capacity491

private theorem source491 : slice oldProgram 491 5 = slice newProgram 491 5 := rfl

theorem at491 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 491 5) s t) :
    Trace M newBounds (slice newProgram 491 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound491 M) s ran.safe⟩ source491

#axiomsClean at491

private def ports496 : List RegionName := ["vmul_29", "vto_copy_24", "vto_copy_4"]

private theorem capacity496 (r : RegionName) (used : r ∈ ports496) :
    oldBounds r = newBounds r := by
  have checked : ports496.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound496 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 496 5) := by
  prove_bound_transfer capacity496

private theorem source496 : slice oldProgram 496 5 = slice newProgram 496 5 := rfl

theorem at496 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 496 5) s t) :
    Trace M newBounds (slice newProgram 496 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound496 M) s ran.safe⟩ source496

#axiomsClean at496

private def ports501 : List RegionName := ["vmul_29", "vmul_30", "vto_copy_18"]

private theorem capacity501 (r : RegionName) (used : r ∈ ports501) :
    oldBounds r = newBounds r := by
  have checked : ports501.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound501 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 501 5) := by
  prove_bound_transfer capacity501

private theorem source501 : slice oldProgram 501 5 = slice newProgram 501 5 := rfl

theorem at501 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 501 5) s t) :
    Trace M newBounds (slice newProgram 501 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound501 M) s ran.safe⟩ source501

#axiomsClean at501

private def ports506 : List RegionName := ["vmul_29", "vmul_31", "vrsqrt_1"]

private theorem capacity506 (r : RegionName) (used : r ∈ ports506) :
    oldBounds r = newBounds r := by
  have checked : ports506.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound506 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 506 5) := by
  prove_bound_transfer capacity506

private theorem source506 : slice oldProgram 506 5 = slice newProgram 506 5 := rfl

theorem at506 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 506 5) s t) :
    Trace M newBounds (slice newProgram 506 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound506 M) s ran.safe⟩ source506

#axiomsClean at506

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
