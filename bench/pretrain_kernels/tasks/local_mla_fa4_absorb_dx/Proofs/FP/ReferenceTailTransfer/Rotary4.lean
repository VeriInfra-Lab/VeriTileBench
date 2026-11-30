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

private def ports453 : List RegionName := ["vadd_11", "vslice_backward", "vslice_backward_1"]

private theorem capacity453 (r : RegionName) (used : r ∈ ports453) :
    oldBounds r = newBounds r := by
  have checked : ports453.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound453 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 453 5) := by
  prove_bound_transfer capacity453

private theorem source453 : slice oldProgram 453 5 = slice newProgram 453 5 := rfl

theorem at453 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 453 5) s t) :
    Trace M newBounds (slice newProgram 453 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound453 M) s ran.safe⟩ source453

#axiomsClean at453

private def ports458 : List RegionName := ["vadd_9", "vslice_backward_2"]

private theorem capacity458 (r : RegionName) (used : r ∈ ports458) :
    oldBounds r = newBounds r := by
  have checked : ports458.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound458 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 458 5) := by
  prove_bound_transfer capacity458

private theorem source458 : slice oldProgram 458 5 = slice newProgram 458 5 := rfl

theorem at458 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 458 5) s t) :
    Trace M newBounds (slice newProgram 458 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound458 M) s ran.safe⟩ source458

#axiomsClean at458

private def ports463 : List RegionName := ["vadd_10", "vslice_backward_3"]

private theorem capacity463 (r : RegionName) (used : r ∈ ports463) :
    oldBounds r = newBounds r := by
  have checked : ports463.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound463 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 463 5) := by
  prove_bound_transfer capacity463

private theorem source463 : slice oldProgram 463 5 = slice newProgram 463 5 := rfl

theorem at463 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 463 5) s t) :
    Trace M newBounds (slice newProgram 463 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound463 M) s ran.safe⟩ source463

#axiomsClean at463

private def ports468 : List RegionName := ["vadd_12", "vslice_backward_2", "vslice_backward_3"]

private theorem capacity468 (r : RegionName) (used : r ∈ ports468) :
    oldBounds r = newBounds r := by
  have checked : ports468.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound468 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 468 5) := by
  prove_bound_transfer capacity468

private theorem source468 : slice oldProgram 468 5 = slice newProgram 468 5 := rfl

theorem at468 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 468 5) s t) :
    Trace M newBounds (slice newProgram 468 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound468 M) s ran.safe⟩ source468

#axiomsClean at468

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
