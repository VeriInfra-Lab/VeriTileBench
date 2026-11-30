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

private def ports511 : List RegionName := ["vmul_30", "vsum_2"]

private theorem capacity511 (r : RegionName) (used : r ∈ ports511) :
    oldBounds r = newBounds r := by
  have checked : ports511.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound511 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 511 6) := by
  prove_bound_transfer capacity511

private theorem source511 : slice oldProgram 511 6 = slice newProgram 511 6 := rfl

theorem at511 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 511 6) s t) :
    Trace M newBounds (slice newProgram 511 6) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound511 M) s ran.safe⟩ source511

#axiomsClean at511

private def ports517 : List RegionName := ["vpow_3", "vrsqrt_1"]

private theorem capacity517 (r : RegionName) (used : r ∈ ports517) :
    oldBounds r = newBounds r := by
  have checked : ports517.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound517 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 517 5) := by
  prove_bound_transfer capacity517

private theorem source517 : slice oldProgram 517 5 = slice newProgram 517 5 := rfl

theorem at517 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 517 5) s t) :
    Trace M newBounds (slice newProgram 517 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound517 M) s ran.safe⟩ source517

#axiomsClean at517

private def ports522 : List RegionName := ["vmul_32", "vsum_2"]

private theorem capacity522 (r : RegionName) (used : r ∈ ports522) :
    oldBounds r = newBounds r := by
  have checked : ports522.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound522 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 522 5) := by
  prove_bound_transfer capacity522

private theorem source522 : slice oldProgram 522 5 = slice newProgram 522 5 := rfl

theorem at522 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 522 5) s t) :
    Trace M newBounds (slice newProgram 522 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound522 M) s ran.safe⟩ source522

#axiomsClean at522

private def ports527 : List RegionName := ["vmul_32", "vmul_33", "vpow_3"]

private theorem capacity527 (r : RegionName) (used : r ∈ ports527) :
    oldBounds r = newBounds r := by
  have checked : ports527.all (fun r => decide (oldBounds r = newBounds r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bound527 (M : Algebra Word) :
    Transfers M oldBounds newBounds (slice oldProgram 527 5) := by
  prove_bound_transfer capacity527

private theorem source527 : slice oldProgram 527 5 = slice newProgram 527 5 := rfl

theorem at527 {M : Algebra Word} {s t : State Word}
    (ran : Trace M oldBounds (slice oldProgram 527 5) s t) :
    Trace M newBounds (slice newProgram 527 5) s t :=
  pin ⟨ran.ran, trace M _ _ _ (bound527 M) s ran.safe⟩ source527

#axiomsClean at527

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceTailTransfer
