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

private def ports428 : List RegionName := ["vadd_9", "vmul_26", "vmul_27"]

private theorem capacity428 (r : RegionName) (used : r ∈ ports428) :
    oldBounds r = newBounds r := by
  have checked : ports428.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound428 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 428 5) := by
  prove_bound_transfer capacity428

private theorem source428 : slice oldProgram 428 5 = slice newProgram 428 5 := rfl

theorem at428 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 428 5) s t) :
    Trace M newBounds (slice newProgram 428 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound428 M) s ran.safe⟩ source428

#axiomsClean at428

private def ports438 : List RegionName := ["vadd_10", "vmul_25", "vmul_28"]

private theorem capacity438 (r : RegionName) (used : r ∈ ports438) :
    oldBounds r = newBounds r := by
  have checked : ports438.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound438 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 438 5) := by
  prove_bound_transfer capacity438

private theorem source438 : slice oldProgram 438 5 = slice newProgram 438 5 := rfl

theorem at438 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 438 5) s t) :
    Trace M newBounds (slice newProgram 438 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound438 M) s ran.safe⟩ source438

#axiomsClean at438

private def ports443 : List RegionName := ["vadd_7", "vslice_backward"]

private theorem capacity443 (r : RegionName) (used : r ∈ ports443) :
    oldBounds r = newBounds r := by
  have checked : ports443.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound443 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 443 5) := by
  prove_bound_transfer capacity443

private theorem source443 : slice oldProgram 443 5 = slice newProgram 443 5 := rfl

theorem at443 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 443 5) s t) :
    Trace M newBounds (slice newProgram 443 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound443 M) s ran.safe⟩ source443

#axiomsClean at443

private def ports448 : List RegionName := ["vadd_8", "vslice_backward_1"]

private theorem capacity448 (r : RegionName) (used : r ∈ ports448) :
    oldBounds r = newBounds r := by
  have checked : ports448.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound448 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 448 5) := by
  prove_bound_transfer capacity448

private theorem source448 : slice oldProgram 448 5 = slice newProgram 448 5 := rfl

theorem at448 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 448 5) s t) :
    Trace M newBounds (slice newProgram 448 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound448 M) s ran.safe⟩ source448

#axiomsClean at448

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
