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

private def ports644 : List RegionName := ["vadd_14", "vmul_38", "vmul_42"]

private theorem capacity644 (r : RegionName) (used : r ∈ ports644) :
    oldBounds r = newBounds r := by
  have checked : ports644.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound644 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 644 5) := by
  prove_bound_transfer capacity644

private theorem source644 : slice oldProgram 644 5 = slice newProgram 644 5 := rfl

theorem at644 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 644 5) s t) :
    Trace M newBounds (slice newProgram 644 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound644 M) s ran.safe⟩ source644

#axiomsClean at644

private def ports649 : List RegionName := ["vadd_14", "vto_copy_27"]

private theorem capacity649 (r : RegionName) (used : r ∈ ports649) :
    oldBounds r = newBounds r := by
  have checked : ports649.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound649 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 649 5) := by
  prove_bound_transfer capacity649

private theorem source649 : slice oldProgram 649 5 = slice newProgram 649 5 := rfl

theorem at649 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 649 5) s t) :
    Trace M newBounds (slice newProgram 649 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound649 M) s ran.safe⟩ source649

#axiomsClean at649

private def ports654 : List RegionName := ["vmm_9", "vto_copy", "vto_copy_27"]

private theorem capacity654 (r : RegionName) (used : r ∈ ports654) :
    oldBounds r = newBounds r := by
  have checked : ports654.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound654 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 654 8) := by
  prove_bound_transfer capacity654

private theorem source654 : slice oldProgram 654 8 = slice newProgram 654 8 := rfl

theorem at654 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 654 8) s t) :
    Trace M newBounds (slice newProgram 654 8) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound654 M) s ran.safe⟩ source654

#axiomsClean at654

private def ports662 : List RegionName := ["out", "vadd_15", "vmm_7", "vmm_9"]

private theorem capacity662 (r : RegionName) (used : r ∈ ports662) :
    oldBounds r = newBounds r := by
  have checked : ports662.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound662 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 662 9) := by
  prove_bound_transfer capacity662

private theorem source662 : slice oldProgram 662 9 = slice newProgram 662 9 := rfl

theorem at662 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 662 9) s t) :
    Trace M newBounds (slice newProgram 662 9) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound662 M) s ran.safe⟩ source662

#axiomsClean at662

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
