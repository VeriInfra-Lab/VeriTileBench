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

private def ports373 : List RegionName := ["vmul_21", "vsum_1"]

private theorem capacity373 (r : RegionName) (used : r ∈ ports373) :
    oldBounds r = newBounds r := by
  have checked : ports373.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound373 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 373 5) := by
  prove_bound_transfer capacity373

private theorem source373 : slice oldProgram 373 5 = slice newProgram 373 5 := rfl

theorem at373 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 373 5) s t) :
    Trace M newBounds (slice newProgram 373 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound373 M) s ran.safe⟩ source373

#axiomsClean at373

private def ports378 : List RegionName := ["vmul_22", "vsum_1"]

private theorem capacity378 (r : RegionName) (used : r ∈ ports378) :
    oldBounds r = newBounds r := by
  have checked : ports378.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound378 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 378 5) := by
  prove_bound_transfer capacity378

private theorem source378 : slice oldProgram 378 5 = slice newProgram 378 5 := rfl

theorem at378 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 378 5) s t) :
    Trace M newBounds (slice newProgram 378 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound378 M) s ran.safe⟩ source378

#axiomsClean at378

private def ports383 : List RegionName := ["vneg", "vsum_1"]

private theorem capacity383 (r : RegionName) (used : r ∈ ports383) :
    oldBounds r = newBounds r := by
  have checked : ports383.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound383 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 383 5) := by
  prove_bound_transfer capacity383

private theorem source383 : slice oldProgram 383 5 = slice newProgram 383 5 := rfl

theorem at383 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 383 5) s t) :
    Trace M newBounds (slice newProgram 383 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound383 M) s ran.safe⟩ source383

#axiomsClean at383

private def ports388 : List RegionName := ["vmul_23", "vneg"]

private theorem capacity388 (r : RegionName) (used : r ∈ ports388) :
    oldBounds r = newBounds r := by
  have checked : ports388.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound388 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 388 5) := by
  prove_bound_transfer capacity388

private theorem source388 : slice oldProgram 388 5 = slice newProgram 388 5 := rfl

theorem at388 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 388 5) s t) :
    Trace M newBounds (slice newProgram 388 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound388 M) s ran.safe⟩ source388

#axiomsClean at388

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
