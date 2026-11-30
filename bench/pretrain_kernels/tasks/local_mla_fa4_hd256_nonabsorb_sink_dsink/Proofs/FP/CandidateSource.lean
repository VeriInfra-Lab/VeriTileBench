import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody
private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds

private abbrev slice (body : List ComputeStmt) (start count : Nat) := (body.drop start).take count

def names : Renaming :=
  ⟨Equiv.refl _, List.formPerm (["candidate_vto_copy_14", "candidate_vto_copy_18", "candidate_vto_copy_19",
    "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23",
    "candidate_vto_copy_24", "candidate_vto_copy_25"] : List RegionName)⟩

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4",
   "candidate_vadd_5", "candidate_vadd_6", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2",
   "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3", "candidate_vgt",
   "candidate_vmasked_fill_2", "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11",
   "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16",
   "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_2", "candidate_vmul_20",
   "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6", "candidate_vmul_7",
   "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt",
   "candidate_vrsqrt_1", "candidate_vsub", "candidate_vsub_1", "candidate_vsub_2", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_14", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2",
   "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_3",
   "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "input0", "parameter0",
   "parameter1", "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6", "parameter7"]

private theorem capacity (r : RegionName) (inside : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem append {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem source0 :
    ProgramCorrespondence names (slice donor 0 24) (slice target 0 24) := by
  prove_register_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 0 24) := by
  prove_bound_transfer capacity
private theorem source1 :
    ProgramCorrespondence names (slice donor 24 24) (slice target 24 24) := by
  prove_register_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 24 24) := by
  prove_bound_transfer capacity
private theorem source2 :
    ProgramCorrespondence names (slice donor 48 24) (slice target 48 24) := by
  prove_register_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 48 24) := by
  prove_bound_transfer capacity
private theorem source3 :
    ProgramCorrespondence names (slice donor 72 17) (slice target 72 17) := by
  prove_register_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 72 17) := by
  prove_bound_transfer capacity
private theorem source4 :
    ProgramCorrespondence names (slice donor 89 24) (slice target 89 24) := by
  prove_register_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 89 24) := by
  prove_bound_transfer capacity
private theorem source5 :
    ProgramCorrespondence names (slice donor 113 24) (slice target 113 24) := by
  prove_register_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 113 24) := by
  prove_bound_transfer capacity
private theorem source6 :
    ProgramCorrespondence names (slice donor 137 10) (slice target 137 10) := by
  prove_register_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 137 10) := by
  prove_bound_transfer capacity
private theorem source7 :
    ProgramCorrespondence names (slice donor 147 24) (slice target 147 24) := by
  prove_register_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 147 24) := by
  prove_bound_transfer capacity
private theorem source8 :
    ProgramCorrespondence names (slice donor 171 25) (slice target 171 25) := by
  prove_register_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 171 25) := by
  prove_bound_transfer capacity
private theorem source9 :
    ProgramCorrespondence names (slice donor 196 22) (slice target 196 22) := by
  prove_register_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 196 22) := by
  prove_bound_transfer capacity
private theorem source10 :
    ProgramCorrespondence names (slice donor 218 24) (slice target 218 24) := by
  prove_register_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 218 24) := by
  prove_bound_transfer capacity
private theorem source11 :
    ProgramCorrespondence names (slice donor 242 24) (slice target 242 24) := by
  prove_register_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 242 24) := by
  prove_bound_transfer capacity
private theorem source12 :
    ProgramCorrespondence names (slice donor 266 28) (slice target 266 28) := by
  prove_register_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 266 28) := by
  prove_bound_transfer capacity
private theorem source13 :
    ProgramCorrespondence names (slice donor 294 26) (slice target 294 26) := by
  prove_register_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 294 26) := by
  prove_bound_transfer capacity

private theorem partition_donor :
    slice donor 0 24 ++
      slice donor 24 24 ++
      slice donor 48 24 ++
      slice donor 72 17 ++
      slice donor 89 24 ++
      slice donor 113 24 ++
      slice donor 137 10 ++
      slice donor 147 24 ++
      slice donor 171 25 ++
      slice donor 196 22 ++
      slice donor 218 24 ++
      slice donor 242 24 ++
      slice donor 266 28 ++
      slice donor 294 26 = donor.take 320 := rfl

private theorem partition_target :
    slice target 0 24 ++
      slice target 24 24 ++
      slice target 48 24 ++
      slice target 72 17 ++
      slice target 89 24 ++
      slice target 113 24 ++
      slice target 137 10 ++
      slice target 147 24 ++
      slice target 171 25 ++
      slice target 196 22 ++
      slice target 218 24 ++
      slice target 242 24 ++
      slice target 266 28 ++
      slice target 294 26 = target.take 320 := rfl

theorem score_source : ProgramCorrespondence names (donor.take 320) (target.take 320) := by
  rw [← partition_donor, ← partition_target]
  simp only [List.append_assoc]
  exact append source0 <|
    append source1 <|
    append source2 <|
    append source3 <|
    append source4 <|
    append source5 <|
    append source6 <|
    append source7 <|
    append source8 <|
    append source9 <|
    append source10 <|
    append source11 <|
    append source12 <|
    source13

private theorem score_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (donor.take 320) := by
  rw [← partition_donor]
  simp only [List.append_assoc]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds0 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds1 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds2 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds3 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds4 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds5 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds6 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds7 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds8 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds9 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds10 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds11 M) <|
    VeriTile.Triton.FP.AbsorbCandidateBounds.append (bounds12 M) <|
    (bounds13 M)

attribute [local irreducible] Kernels.candidate relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (donor.take 320) (relabel names.symm s) t) :
    Trace M limits (target.take 320) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (score_bounds M) _ ran.safe
  exact score_source.transfer_trace M limits s t ran.ran safe

#axiomsClean score_source
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSource
