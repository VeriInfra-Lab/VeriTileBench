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

private def ports624 : List RegionName := ["vdiv_1", "vmul_40"]

private theorem capacity624 (r : RegionName) (used : r ∈ ports624) :
    oldBounds r = newBounds r := by
  have checked : ports624.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound624 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 624 5) := by
  prove_bound_transfer capacity624

private theorem source624 : slice oldProgram 624 5 = slice newProgram 624 5 := rfl

theorem at624 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 624 5) s t) :
    Trace M newBounds (slice newProgram 624 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound624 M) s ran.safe⟩ source624

#axiomsClean at624

private def ports629 : List RegionName := ["vpow_6", "vto_copy_16"]

private theorem capacity629 (r : RegionName) (used : r ∈ ports629) :
    oldBounds r = newBounds r := by
  have checked : ports629.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound629 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 629 5) := by
  prove_bound_transfer capacity629

private theorem source629 : slice oldProgram 629 5 = slice newProgram 629 5 := rfl

theorem at629 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 629 5) s t) :
    Trace M newBounds (slice newProgram 629 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound629 M) s ran.safe⟩ source629

#axiomsClean at629

private def ports634 : List RegionName := ["vmul_41", "vpow_6"]

private theorem capacity634 (r : RegionName) (used : r ∈ ports634) :
    oldBounds r = newBounds r := by
  have checked : ports634.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound634 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 634 5) := by
  prove_bound_transfer capacity634

private theorem source634 : slice oldProgram 634 5 = slice newProgram 634 5 := rfl

theorem at634 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 634 5) s t) :
    Trace M newBounds (slice newProgram 634 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound634 M) s ran.safe⟩ source634

#axiomsClean at634

private def ports639 : List RegionName := ["vdiv_1", "vmul_41", "vmul_42"]

private theorem capacity639 (r : RegionName) (used : r ∈ ports639) :
    oldBounds r = newBounds r := by
  have checked : ports639.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound639 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 639 5) := by
  prove_bound_transfer capacity639

private theorem source639 : slice oldProgram 639 5 = slice newProgram 639 5 := rfl

theorem at639 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 639 5) s t) :
    Trace M newBounds (slice newProgram 639 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound639 M) s ran.safe⟩ source639

#axiomsClean at639

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
