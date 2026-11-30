import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseQueryComputation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceStart

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad
open SparseCandidateParameters (Inputs)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def scratch : List RegionName :=
  ["vadd", "vadd_1", "vmul", "vmul_1", "vmul_2", "vmul_3", "vmul_4",
   "vmul_5", "vmul_6", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
   "vto_copy_5", "vto_copy_6", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vcat",
   "vcat_1", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmul_7",
   "vmul_8", "vmul_9", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14",
   "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vpow_1", "vpow_2", "vrsqrt",
   "vrsqrt_1", "vsub", "vsub_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19"]

private def candidateName (r : RegionName) : RegionName := ⟨"candidate_" ++ r.name⟩

private def ports : List RegionName :=
  (["input0", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5",
    "parameter6"] : List RegionName) ++ scratch.map candidateName

private def regions : List (RegionName × RegionName) :=
  (scratch.map (fun r => (candidateName r, r))) ++ (scratch.map (fun r => (r, candidateName r)))

def names : Renaming :=
  ⟨Equiv.refl _, equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev target := local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original.surfaceBody
private abbrev firstBounds := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev limits := local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (body : List ComputeStmt) (offset length : Nat) := (body.drop offset).take length

private theorem capacity (port : RegionName) (used : port ∈ ports) :
    firstBounds port = sourceBounds names limits port := by
  have all : ports.all (fun r => decide (firstBounds r = sourceBounds names limits r)) =
      Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all port used)

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons step _ rest => exact .cons step rest

attribute [local irreducible] Transfers

private theorem binds0 :
    ProgramCorrespondence names (slice donor 0 12) (slice target 0 12) := by
  prove_reduction_correspondence

private theorem bounded0 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 0 12) := by
  prove_bound_transfer capacity

private theorem binds1 :
    ProgramCorrespondence names (slice donor 12 12) (slice target 12 12) := by
  prove_reduction_correspondence

private theorem bounded1 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 12 12) := by
  prove_bound_transfer capacity

private theorem binds2 :
    ProgramCorrespondence names (slice donor 24 12) (slice target 24 12) := by
  prove_reduction_correspondence

private theorem bounded2 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 24 12) := by
  prove_bound_transfer capacity

private theorem binds3 :
    ProgramCorrespondence names (slice donor 36 12) (slice target 36 12) := by
  prove_reduction_correspondence

private theorem bounded3 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 36 12) := by
  prove_bound_transfer capacity

private theorem binds4 :
    ProgramCorrespondence names (slice donor 48 12) (slice target 48 12) := by
  prove_reduction_correspondence

private theorem bounded4 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 48 12) := by
  prove_bound_transfer capacity

private theorem binds5 :
    ProgramCorrespondence names (slice donor 60 12) (slice target 60 12) := by
  prove_reduction_correspondence

private theorem bounded5 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 60 12) := by
  prove_bound_transfer capacity

private theorem binds6 :
    ProgramCorrespondence names (slice donor 72 12) (slice target 72 12) := by
  prove_reduction_correspondence

private theorem bounded6 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 72 12) := by
  prove_bound_transfer capacity

private theorem binds7 :
    ProgramCorrespondence names (slice donor 84 12) (slice target 84 12) := by
  prove_reduction_correspondence

private theorem bounded7 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 84 12) := by
  prove_bound_transfer capacity

private theorem binds8 :
    ProgramCorrespondence names (slice donor 96 12) (slice target 96 12) := by
  prove_reduction_correspondence

private theorem bounded8 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 96 12) := by
  prove_bound_transfer capacity

private theorem binds9 :
    ProgramCorrespondence names (slice donor 108 12) (slice target 108 12) := by
  prove_reduction_correspondence

private theorem bounded9 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 108 12) := by
  prove_bound_transfer capacity

private theorem binds10 :
    ProgramCorrespondence names (slice donor 120 12) (slice target 120 12) := by
  prove_reduction_correspondence

private theorem bounded10 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 120 12) := by
  prove_bound_transfer capacity

private theorem binds11 :
    ProgramCorrespondence names (slice donor 132 12) (slice target 132 12) := by
  prove_reduction_correspondence

private theorem bounded11 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 132 12) := by
  prove_bound_transfer capacity

private theorem binds12 :
    ProgramCorrespondence names (slice donor 144 12) (slice target 144 12) := by
  prove_reduction_correspondence

private theorem bounded12 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 144 12) := by
  prove_bound_transfer capacity

private theorem binds13 :
    ProgramCorrespondence names (slice donor 156 12) (slice target 156 12) := by
  prove_reduction_correspondence

private theorem bounded13 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 156 12) := by
  prove_bound_transfer capacity

private theorem binds14 :
    ProgramCorrespondence names (slice donor 168 12) (slice target 168 12) := by
  prove_reduction_correspondence

private theorem bounded14 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 168 12) := by
  prove_bound_transfer capacity

private theorem binds15 :
    ProgramCorrespondence names (slice donor 180 12) (slice target 180 12) := by
  prove_reduction_correspondence

private theorem bounded15 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 180 12) := by
  prove_bound_transfer capacity

private theorem binds16 :
    ProgramCorrespondence names (slice donor 192 12) (slice target 192 12) := by
  prove_reduction_correspondence

private theorem bounded16 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 192 12) := by
  prove_bound_transfer capacity

private theorem binds17 :
    ProgramCorrespondence names (slice donor 204 12) (slice target 204 12) := by
  prove_reduction_correspondence

private theorem bounded17 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 204 12) := by
  prove_bound_transfer capacity

private theorem binds18 :
    ProgramCorrespondence names (slice donor 216 12) (slice target 216 12) := by
  prove_reduction_correspondence

private theorem bounded18 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 216 12) := by
  prove_bound_transfer capacity

private theorem binds19 :
    ProgramCorrespondence names (slice donor 228 12) (slice target 228 12) := by
  prove_reduction_correspondence

private theorem bounded19 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 228 12) := by
  prove_bound_transfer capacity

private theorem binds20 :
    ProgramCorrespondence names (slice donor 240 12) (slice target 240 12) := by
  prove_reduction_correspondence

private theorem bounded20 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 240 12) := by
  prove_bound_transfer capacity

private theorem binds21 :
    ProgramCorrespondence names (slice donor 252 4) (slice target 252 4) := by
  prove_reduction_correspondence

private theorem bounded21 (M : Algebra Word) :
    Transfers M firstBounds (sourceBounds names limits) (slice donor 252 4) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 0 12 ++ (
      slice donor 12 12 ++ (
      slice donor 24 12 ++ (
      slice donor 36 12 ++ (
      slice donor 48 12 ++ (
      slice donor 60 12 ++ (
      slice donor 72 12 ++ (
      slice donor 84 12 ++ (
      slice donor 96 12 ++ (
      slice donor 108 12 ++ (
      slice donor 120 12 ++ (
      slice donor 132 12 ++ (
      slice donor 144 12 ++ (
      slice donor 156 12 ++ (
      slice donor 168 12 ++ (
      slice donor 180 12 ++ (
      slice donor 192 12 ++ (
      slice donor 204 12 ++ (
      slice donor 216 12 ++ (
      slice donor 228 12 ++ (
      slice donor 240 12 ++ (
      slice donor 252 4))))))))))))))))))))) = donor.take 256 := rfl

private theorem target_layout :
    slice target 0 12 ++ (
      slice target 12 12 ++ (
      slice target 24 12 ++ (
      slice target 36 12 ++ (
      slice target 48 12 ++ (
      slice target 60 12 ++ (
      slice target 72 12 ++ (
      slice target 84 12 ++ (
      slice target 96 12 ++ (
      slice target 108 12 ++ (
      slice target 120 12 ++ (
      slice target 132 12 ++ (
      slice target 144 12 ++ (
      slice target 156 12 ++ (
      slice target 168 12 ++ (
      slice target 180 12 ++ (
      slice target 192 12 ++ (
      slice target 204 12 ++ (
      slice target 216 12 ++ (
      slice target 228 12 ++ (
      slice target 240 12 ++ (
      slice target 252 4))))))))))))))))))))) = target.take 256 := rfl

theorem binding : ProgramCorrespondence names (donor.take 256) (target.take 256) :=
    donor_layout ▸ target_layout ▸ (join (binds0) (
      join (binds1) (
      join (binds2) (
      join (binds3) (
      join (binds4) (
      join (binds5) (
      join (binds6) (
      join (binds7) (
      join (binds8) (
      join (binds9) (
      join (binds10) (
      join (binds11) (
      join (binds12) (
      join (binds13) (
      join (binds14) (
      join (binds15) (
      join (binds16) (
      join (binds17) (
      join (binds18) (
      join (binds19) (
      join (binds20) (
      (binds21)))))))))))))))))))))))

theorem bounded (M : Algebra Word) : Transfers M firstBounds (sourceBounds names limits) (donor.take 256) :=
    donor_layout ▸ (append (bounded0 M) (
      append (bounded1 M) (
      append (bounded2 M) (
      append (bounded3 M) (
      append (bounded4 M) (
      append (bounded5 M) (
      append (bounded6 M) (
      append (bounded7 M) (
      append (bounded8 M) (
      append (bounded9 M) (
      append (bounded10 M) (
      append (bounded11 M) (
      append (bounded12 M) (
      append (bounded13 M) (
      append (bounded14 M) (
      append (bounded15 M) (
      append (bounded16 M) (
      append (bounded17 M) (
      append (bounded18 M) (
      append (bounded19 M) (
      append (bounded20 M) (
      (bounded21 M)))))))))))))))))))))))

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (SparseQueryComputation.backend rest) limits (target.take 256) s t ∧
      SparseQueryComputation.Ready (relabel names.symm t) := by
  have initial : Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.wq,
      source_memory (names := names) (by decide +kernel) input.gq,
      source_memory (names := names) (by decide +kernel) input.projQ,
      source_memory (names := names) (by decide +kernel) input.wk,
      source_memory (names := names) (by decide +kernel) input.gk,
      source_memory (names := names) (by decide +kernel) input.projK,
      source_memory (names := names) (by decide +kernel) input.wo,
      source_memory (names := names) (by decide +kernel) input.tokens⟩
  obtain ⟨t, ran, words⟩ := SparseQueryComputation.throughRotation rest _ initial
  let M := SparseQueryComputation.backend rest
  have checked := trace M firstBounds (sourceBounds names limits) (donor.take 256) (bounded M) _ ran.safe
  exact ⟨relabel names t, binding.transfer_trace M limits s t ran.ran checked,
    (relabel_inverse names.symm t).symm ▸ words⟩

#axiomsClean binding
#axiomsClean bounded
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceStart
