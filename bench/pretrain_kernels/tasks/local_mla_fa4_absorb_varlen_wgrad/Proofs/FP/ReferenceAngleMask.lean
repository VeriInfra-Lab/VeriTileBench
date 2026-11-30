import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceAngleMask

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_varlen_fwd

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 14500000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_absorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev oldBounds := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds
private abbrev limits := BufferBounds.bounds
private abbrev slice (program : List ComputeStmt) (start width : Nat) := (program.drop start).take width

abbrev Cosines (s : State Word) :=
  MemoryAs s "vto_copy_14" 32 (fun _ => bf (ReferenceTrigonometry.narrow ReferenceTrigonometry.cosine))

abbrev Sines (s : State Word) :=
  MemoryAs s "vto_copy_15" 32 (fun _ => bf (ReferenceTrigonometry.narrow ReferenceTrigonometry.sine))

abbrev Mask (s : State Word) := MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))

private def registerNames : List (RegName × RegName) :=
  [("r15_value", "r37_value"),
   ("r15_z", "r37_z"),
   ("r16_value", "r15_value"),
   ("r16_z", "r15_z"),
   ("r17_value", "r16_value"),
   ("r17_z", "r16_z"),
   ("r18_value", "r17_value"),
   ("r18_z", "r17_z"),
   ("r19_value", "r18_value"),
   ("r19_z", "r18_z"),
   ("r20_value", "r19_value"),
   ("r20_z", "r19_z"),
   ("r21_value", "r20_value"),
   ("r21_z", "r20_z"),
   ("r22_value", "r21_value"),
   ("r22_z", "r21_z"),
   ("r23_value", "r22_value"),
   ("r23_z", "r22_z"),
   ("r24_value", "r23_value"),
   ("r24_z", "r23_z"),
   ("r25_value", "r24_value"),
   ("r25_z", "r24_z"),
   ("r26_value", "r25_value"),
   ("r26_z", "r25_z"),
   ("r27_value", "r26_value"),
   ("r27_z", "r26_z"),
   ("r28_value", "r27_value"),
   ("r28_z", "r27_z"),
   ("r29_value", "r28_value"),
   ("r29_z", "r28_z"),
   ("r30_value", "r29_value"),
   ("r30_z", "r29_z"),
   ("r31_value", "r30_value"),
   ("r31_z", "r30_z"),
   ("r32_lane", "r33_lane"),
   ("r32_value", "r31_value"),
   ("r32_z", "r31_z"),
   ("r33_lane", "r32_lane"),
   ("r33_value", "r32_value"),
   ("r33_z", "r32_z"),
   ("r34_value", "r33_value"),
   ("r34_z", "r33_z"),
   ("r35_value", "r34_value"),
   ("r35_z", "r34_z"),
   ("r36_value", "r35_value"),
   ("r36_z", "r35_z"),
   ("r37_value", "r36_value"),
   ("r37_z", "r36_z")]

private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registerNames
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), Equiv.refl _⟩

private def ports : List RegionName :=
  ["vbitwise_and", "vcat", "vcat_1", "vcat_2", "vcos", "vcumsum_1", "vdiv", "veq", "vindex", "vindex_1", "vmul_7", "vmul_8", "vne", "vpow_1", "vreciprocal", "vsin", "vsub", "vsub_1", "vto_copy_14", "vto_copy_15", "vtril", "vwhere"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    oldBounds r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (oldBounds r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem concatenate {a b c d : List ComputeStmt} (early : ProgramCorrespondence names a b)
    (later : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction early with
  | empty => exact later
  | cons head _ ih => exact .cons head ih

private theorem binding0 : ProgramCorrespondence names
    (slice donor 80 16) (slice target 75 16) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 80 16) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names
    (slice donor 96 16) (slice target 91 16) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 96 16) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names
    (slice donor 112 16) (slice target 107 16) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 112 16) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names
    (slice donor 128 16) (slice target 123 16) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 128 16) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names
    (slice donor 144 16) (slice target 139 16) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 144 16) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names
    (slice donor 160 22) (slice target 155 22) := by
  prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice donor 160 22) := by
  prove_bound_transfer capacity

private theorem layoutOld :
    slice donor 80 16 ++ (slice donor 96 16 ++ (slice donor 112 16 ++
      (slice donor 128 16 ++ (slice donor 144 16 ++ slice donor 160 22)))) = slice donor 80 102 := rfl

private theorem layoutNew :
    slice target 75 16 ++ (slice target 91 16 ++ (slice target 107 16 ++
      (slice target 123 16 ++ (slice target 139 16 ++ slice target 155 22)))) = slice target 75 102 := rfl

private theorem matching : ProgramCorrespondence names (slice donor 80 102) (slice target 75 102) :=
  layoutOld ▸ layoutNew ▸ concatenate binding0 (concatenate binding1 (concatenate binding2
    (concatenate binding3 (concatenate binding4 binding5))))

private theorem capacities (M : Algebra Word) : Transfers M oldBounds (sourceBounds names limits) (slice donor 80 102) :=
  layoutOld ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M)
    (append (bounds3 M) (append (bounds4 M) (bounds5 M)))))

private theorem positionSource :
    (ReferencePosition.Index.code 128).surfaceBody = slice donor 80 4 := rfl

private theorem phases :
    slice donor 80 4 ++ (slice donor 84 25 ++ (slice donor 109 35 ++ slice donor 144 38)) =
    slice donor 80 102 := rfl

private theorem atDonor (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) oldBounds (slice donor 80 102) s t ∧ Cosines t ∧ Sines t ∧ Mask t := by
  let M := backend rest
  let index := ReferencePosition.Index.evaluate M 128 s
  have position : Trace M oldBounds (slice donor 80 4) s index.val :=
    pin ⟨index.property, ReferencePosition.Index.safe M 128 s oldBounds (by decide +kernel)⟩ positionSource
  have word := ReferencePosition.Index.first M 128 s (by decide)
  obtain ⟨a, frequency, scaled⟩ := local_mla_fa4_absorb_varlen_fwd.AngleFrequency.reference rest index.val
  have carried := (preserved M "vcat" 0 _ (by decide +kernel) _ _ frequency.ran).trans word
  obtain ⟨b, angle, cosine, sine⟩ := ReferenceTrigonometry.execute rest a carried scaled
  let maskNames := local_mla_fa4_absorb_varlen_fwd.ReferenceSource.names
  obtain ⟨u, rawMask, cell⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskRun.execute
    rest Bool.false (relabel maskNames.symm b)
  have mask := local_mla_fa4_absorb_varlen_fwd.ReferenceSource.Mask.transport M b u rawMask
  exact ⟨relabel maskNames u, pin (position.concat (frequency.concat (angle.concat mask))) phases,
    keep mask (by decide +kernel) cosine, keep mask (by decide +kernel) sine,
    target_memory (names := maskNames) (by decide +kernel) cell⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice target 75 102) s t ∧ Cosines t ∧ Sines t ∧ Mask t := by
  let M := backend rest
  let seed := relabel names.symm s
  obtain ⟨t, ran, cosine, sine, mask⟩ := atDonor rest seed
  have safe := trace M oldBounds (sourceBounds names limits) _ (capacities M) seed ran.safe
  exact ⟨relabel names t, matching.transfer_trace M limits s t ran.ran safe,
    target_memory (names := names) rfl cosine, target_memory (names := names) rfl sine,
    target_memory (names := names) rfl mask⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceAngleMask
