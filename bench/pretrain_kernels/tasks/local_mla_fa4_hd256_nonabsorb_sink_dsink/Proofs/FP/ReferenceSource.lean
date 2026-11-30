import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (start count : Nat) := (body.drop start).take count

private def earlyPorts : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4",
   "parameter5", "parameter6", "vadd", "vadd_1", "vmul",
   "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5",
   "vmul_6", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vto_copy_6"]

private theorem early_capacity (r : RegionName) (inside : r ∈ earlyPorts) : former r = limits r := by
  have checked : earlyPorts.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem early_source : donor.take 80 = target.take 80 := rfl

private theorem earlyBounds0 (M : Algebra Word) :
    Transfers M former limits (slice donor 0 20) := by
  prove_bound_transfer early_capacity
private theorem earlyBounds1 (M : Algebra Word) :
    Transfers M former limits (slice donor 20 20) := by
  prove_bound_transfer early_capacity
private theorem earlyBounds2 (M : Algebra Word) :
    Transfers M former limits (slice donor 40 20) := by
  prove_bound_transfer early_capacity
private theorem earlyBounds3 (M : Algebra Word) :
    Transfers M former limits (slice donor 60 20) := by
  prove_bound_transfer early_capacity

private theorem early_layout :
    slice donor 0 20 ++
      slice donor 20 20 ++
      slice donor 40 20 ++
      slice donor 60 20 = donor.take 80 := rfl

private theorem early_bounds (M : Algebra Word) : Transfers M former limits (donor.take 80) := by
  rw [← early_layout]
  simp only [List.append_assoc]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (earlyBounds0 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (earlyBounds1 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (earlyBounds2 M) <|
    (earlyBounds3 M)

theorem initial (M : Algebra Word) (s t : State Word) (ran : Trace M former (donor.take 80) s t) :
    Trace M limits (target.take 80) s t :=
  pin ⟨ran.ran, trace M former limits (donor.take 80) (early_bounds M) s ran.safe⟩ early_source

def names : Renaming :=
  ⟨Equiv.refl _, List.formPerm (["vto_copy_18", "vto_copy_19", "vto_copy_20", "vto_copy_21",
      "vto_copy_22"] : List RegionName)⟩

private def middlePorts : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vadd_4", "vadd_5",
   "vadd_6", "vbmm", "vcat", "vcat_1", "vcat_2",
   "vcat_3", "vmasked_fill", "vmean", "vmean_1", "vmm",
   "vmm_1", "vmm_2", "vmm_3", "vmul_10", "vmul_11",
   "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16",
   "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_8",
   "vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1",
   "vsub", "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_18",
   "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_3",
   "vto_copy_4", "vto_copy_5"]

private theorem middle_capacity (r : RegionName) (inside : r ∈ middlePorts) :
    former r = sourceBounds names limits r := by
  have checked : middlePorts.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem middleSource0 :
    ProgramCorrespondence names (slice donor 99 19) (slice target 99 19) := by
  prove_register_correspondence

private theorem middleBounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 99 19) := by
  prove_bound_transfer middle_capacity
private theorem middleSource1 :
    ProgramCorrespondence names (slice donor 118 19) (slice target 118 19) := by
  prove_register_correspondence

private theorem middleBounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 118 19) := by
  prove_bound_transfer middle_capacity
private theorem middleSource2 :
    ProgramCorrespondence names (slice donor 137 19) (slice target 137 19) := by
  prove_register_correspondence

private theorem middleBounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 137 19) := by
  prove_bound_transfer middle_capacity
private theorem middleSource3 :
    ProgramCorrespondence names (slice donor 156 20) (slice target 156 20) := by
  prove_register_correspondence

private theorem middleBounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 156 20) := by
  prove_bound_transfer middle_capacity
private theorem middleSource4 :
    ProgramCorrespondence names (slice donor 176 19) (slice target 176 19) := by
  prove_register_correspondence

private theorem middleBounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 176 19) := by
  prove_bound_transfer middle_capacity
private theorem middleSource5 :
    ProgramCorrespondence names (slice donor 195 18) (slice target 195 18) := by
  prove_register_correspondence

private theorem middleBounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 195 18) := by
  prove_bound_transfer middle_capacity
private theorem middleSource6 :
    ProgramCorrespondence names (slice donor 213 22) (slice target 213 22) := by
  prove_register_correspondence

private theorem middleBounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 213 22) := by
  prove_bound_transfer middle_capacity
private theorem middleSource7 :
    ProgramCorrespondence names (slice donor 235 24) (slice target 235 24) := by
  prove_register_correspondence

private theorem middleBounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 235 24) := by
  prove_bound_transfer middle_capacity
private theorem middleSource8 :
    ProgramCorrespondence names (slice donor 259 24) (slice target 259 24) := by
  prove_register_correspondence

private theorem middleBounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 259 24) := by
  prove_bound_transfer middle_capacity
private theorem middleSource9 :
    ProgramCorrespondence names (slice donor 283 24) (slice target 283 24) := by
  prove_register_correspondence

private theorem middleBounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 283 24) := by
  prove_bound_transfer middle_capacity

private theorem donor_layout :
    slice donor 99 19 ++
      slice donor 118 19 ++
      slice donor 137 19 ++
      slice donor 156 20 ++
      slice donor 176 19 ++
      slice donor 195 18 ++
      slice donor 213 22 ++
      slice donor 235 24 ++
      slice donor 259 24 ++
      slice donor 283 24 = slice donor 99 208 := rfl

private theorem target_layout :
    slice target 99 19 ++
      slice target 118 19 ++
      slice target 137 19 ++
      slice target 156 20 ++
      slice target 176 19 ++
      slice target 195 18 ++
      slice target 213 22 ++
      slice target 235 24 ++
      slice target 259 24 ++
      slice target 283 24 = slice target 99 208 := rfl

theorem middle_source : ProgramCorrespondence names (slice donor 99 208) (slice target 99 208) := by
  rw [← donor_layout, ← target_layout]
  simp only [List.append_assoc]
  exact append middleSource0 <|
    append middleSource1 <|
    append middleSource2 <|
    append middleSource3 <|
    append middleSource4 <|
    append middleSource5 <|
    append middleSource6 <|
    append middleSource7 <|
    append middleSource8 <|
    middleSource9

private theorem middle_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 99 208) := by
  rw [← donor_layout]
  simp only [List.append_assoc]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds0 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds1 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds2 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds3 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds4 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds5 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds6 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds7 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (middleBounds8 M) <|
    (middleBounds9 M)

attribute [local irreducible] Kernels.original relabel in
theorem middle (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 99 208) (relabel names.symm s) t) :
    Trace M limits (slice target 99 208) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (middle_bounds M) _ ran.safe
  exact middle_source.transfer_trace M limits s t ran.ran safe

#axiomsClean initial
#axiomsClean middle_source
#axiomsClean middle

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSource
