import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.TraceFrames
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Outputs
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Safety
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource else originalSource

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (io α) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model M,pids := fun _ => 0}]
  outputPrecision := [.real]

theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (io α).InBounds bounds vals at boundedIO
  have wide := capacity_io vals bounds boundedIO
  let job : Invocation α := {kernel := source Bool.false,backend := model M,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace M seed) := ⟨originalTrace M seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace M seed) := ⟨candidateTrace M seed⟩
  refine ⟨?_,?_,left.s66,right.s67,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe M bounds wide seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe M bounds wide seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using original_trace_run M seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using candidate_trace_run M seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s66.mem "out" (TileShape.linearIndex [32] j))=
      mapCell id (right.s67.mem "out" (TileShape.linearIndex [32] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal M seed left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ovto_copy := outside_of_lanes (n := 512) q "vto_copy" offset fun i => by
      have h : q≠"vto_copy" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (0 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm := outside_of_lanes (n := 1) q "vlinalg_vector_norm" offset fun i => by
      have h : q≠"vlinalg_vector_norm" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (1 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_1 := outside_of_lanes (n := 512) q "vto_copy_1" offset fun i => by
      have h : q≠"vto_copy_1" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (2 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_1 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_1" offset fun i => by
      have h : q≠"vlinalg_vector_norm_1" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (3 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_2 := outside_of_lanes (n := 512) q "vto_copy_2" offset fun i => by
      have h : q≠"vto_copy_2" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (4 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_2 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_2" offset fun i => by
      have h : q≠"vlinalg_vector_norm_2" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (5 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_3 := outside_of_lanes (n := 512) q "vto_copy_3" offset fun i => by
      have h : q≠"vto_copy_3" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (6 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_3 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_3" offset fun i => by
      have h : q≠"vlinalg_vector_norm_3" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (7 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_4 := outside_of_lanes (n := 512) q "vto_copy_4" offset fun i => by
      have h : q≠"vto_copy_4" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (8 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_4 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_4" offset fun i => by
      have h : q≠"vlinalg_vector_norm_4" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (9 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_5 := outside_of_lanes (n := 512) q "vto_copy_5" offset fun i => by
      have h : q≠"vto_copy_5" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (10 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_5 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_5" offset fun i => by
      have h : q≠"vlinalg_vector_norm_5" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (11 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_6 := outside_of_lanes (n := 512) q "vto_copy_6" offset fun i => by
      have h : q≠"vto_copy_6" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (12 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_6 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_6" offset fun i => by
      have h : q≠"vlinalg_vector_norm_6" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (13 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_7 := outside_of_lanes (n := 512) q "vto_copy_7" offset fun i => by
      have h : q≠"vto_copy_7" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (14 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_7 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_7" offset fun i => by
      have h : q≠"vlinalg_vector_norm_7" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (15 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_8 := outside_of_lanes (n := 512) q "vto_copy_8" offset fun i => by
      have h : q≠"vto_copy_8" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (16 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_8 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_8" offset fun i => by
      have h : q≠"vlinalg_vector_norm_8" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (17 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_9 := outside_of_lanes (n := 512) q "vto_copy_9" offset fun i => by
      have h : q≠"vto_copy_9" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (18 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_9 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_9" offset fun i => by
      have h : q≠"vlinalg_vector_norm_9" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (19 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_10 := outside_of_lanes (n := 512) q "vto_copy_10" offset fun i => by
      have h : q≠"vto_copy_10" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (20 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_10 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_10" offset fun i => by
      have h : q≠"vlinalg_vector_norm_10" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (21 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_11 := outside_of_lanes (n := 512) q "vto_copy_11" offset fun i => by
      have h : q≠"vto_copy_11" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (22 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_11 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_11" offset fun i => by
      have h : q≠"vlinalg_vector_norm_11" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (23 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_12 := outside_of_lanes (n := 512) q "vto_copy_12" offset fun i => by
      have h : q≠"vto_copy_12" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (24 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_12 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_12" offset fun i => by
      have h : q≠"vlinalg_vector_norm_12" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (25 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_13 := outside_of_lanes (n := 512) q "vto_copy_13" offset fun i => by
      have h : q≠"vto_copy_13" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (26 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_13 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_13" offset fun i => by
      have h : q≠"vlinalg_vector_norm_13" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (27 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_14 := outside_of_lanes (n := 512) q "vto_copy_14" offset fun i => by
      have h : q≠"vto_copy_14" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (28 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_14 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_14" offset fun i => by
      have h : q≠"vlinalg_vector_norm_14" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (29 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_15 := outside_of_lanes (n := 512) q "vto_copy_15" offset fun i => by
      have h : q≠"vto_copy_15" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (30 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_15 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_15" offset fun i => by
      have h : q≠"vlinalg_vector_norm_15" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (31 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_16 := outside_of_lanes (n := 512) q "vto_copy_16" offset fun i => by
      have h : q≠"vto_copy_16" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (32 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_16 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_16" offset fun i => by
      have h : q≠"vlinalg_vector_norm_16" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (33 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_17 := outside_of_lanes (n := 512) q "vto_copy_17" offset fun i => by
      have h : q≠"vto_copy_17" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (34 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_17 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_17" offset fun i => by
      have h : q≠"vlinalg_vector_norm_17" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (35 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_18 := outside_of_lanes (n := 512) q "vto_copy_18" offset fun i => by
      have h : q≠"vto_copy_18" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (36 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_18 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_18" offset fun i => by
      have h : q≠"vlinalg_vector_norm_18" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (37 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_19 := outside_of_lanes (n := 512) q "vto_copy_19" offset fun i => by
      have h : q≠"vto_copy_19" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (38 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_19 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_19" offset fun i => by
      have h : q≠"vlinalg_vector_norm_19" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (39 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_20 := outside_of_lanes (n := 512) q "vto_copy_20" offset fun i => by
      have h : q≠"vto_copy_20" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (40 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_20 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_20" offset fun i => by
      have h : q≠"vlinalg_vector_norm_20" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (41 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_21 := outside_of_lanes (n := 512) q "vto_copy_21" offset fun i => by
      have h : q≠"vto_copy_21" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (42 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_21 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_21" offset fun i => by
      have h : q≠"vlinalg_vector_norm_21" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (43 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_22 := outside_of_lanes (n := 512) q "vto_copy_22" offset fun i => by
      have h : q≠"vto_copy_22" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (44 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_22 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_22" offset fun i => by
      have h : q≠"vlinalg_vector_norm_22" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (45 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_23 := outside_of_lanes (n := 512) q "vto_copy_23" offset fun i => by
      have h : q≠"vto_copy_23" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (46 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_23 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_23" offset fun i => by
      have h : q≠"vlinalg_vector_norm_23" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (47 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_24 := outside_of_lanes (n := 512) q "vto_copy_24" offset fun i => by
      have h : q≠"vto_copy_24" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (48 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_24 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_24" offset fun i => by
      have h : q≠"vlinalg_vector_norm_24" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (49 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_25 := outside_of_lanes (n := 512) q "vto_copy_25" offset fun i => by
      have h : q≠"vto_copy_25" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (50 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_25 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_25" offset fun i => by
      have h : q≠"vlinalg_vector_norm_25" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (51 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_26 := outside_of_lanes (n := 512) q "vto_copy_26" offset fun i => by
      have h : q≠"vto_copy_26" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (52 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_26 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_26" offset fun i => by
      have h : q≠"vlinalg_vector_norm_26" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (53 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_27 := outside_of_lanes (n := 512) q "vto_copy_27" offset fun i => by
      have h : q≠"vto_copy_27" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (54 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_27 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_27" offset fun i => by
      have h : q≠"vlinalg_vector_norm_27" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (55 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_28 := outside_of_lanes (n := 512) q "vto_copy_28" offset fun i => by
      have h : q≠"vto_copy_28" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (56 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_28 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_28" offset fun i => by
      have h : q≠"vlinalg_vector_norm_28" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (57 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_29 := outside_of_lanes (n := 512) q "vto_copy_29" offset fun i => by
      have h : q≠"vto_copy_29" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (58 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_29 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_29" offset fun i => by
      have h : q≠"vlinalg_vector_norm_29" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (59 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_30 := outside_of_lanes (n := 512) q "vto_copy_30" offset fun i => by
      have h : q≠"vto_copy_30" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (60 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_30 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_30" offset fun i => by
      have h : q≠"vlinalg_vector_norm_30" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (61 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_31 := outside_of_lanes (n := 512) q "vto_copy_31" offset fun i => by
      have h : q≠"vto_copy_31" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (62 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovlinalg_vector_norm_31 := outside_of_lanes (n := 1) q "vlinalg_vector_norm_31" offset fun i => by
      have h : q≠"vlinalg_vector_norm_31" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (63 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovstack := outside_of_lanes (n := 32) q "vstack" offset fun i => by
      have h : q≠"vstack" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.2 (64 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_32 := outside_of_lanes (n := 32) q "vto_copy_32" offset fun i => by
      have h : q≠"vto_copy_32" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.2 (65 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 32) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame M seed left q offset ovto_copy ovlinalg_vector_norm ovto_copy_1 ovlinalg_vector_norm_1 ovto_copy_2 ovlinalg_vector_norm_2 ovto_copy_3 ovlinalg_vector_norm_3 ovto_copy_4 ovlinalg_vector_norm_4 ovto_copy_5 ovlinalg_vector_norm_5 ovto_copy_6 ovlinalg_vector_norm_6 ovto_copy_7 ovlinalg_vector_norm_7 ovto_copy_8 ovlinalg_vector_norm_8 ovto_copy_9 ovlinalg_vector_norm_9 ovto_copy_10 ovlinalg_vector_norm_10 ovto_copy_11 ovlinalg_vector_norm_11 ovto_copy_12 ovlinalg_vector_norm_12 ovto_copy_13 ovlinalg_vector_norm_13 ovto_copy_14 ovlinalg_vector_norm_14 ovto_copy_15 ovlinalg_vector_norm_15 ovto_copy_16 ovlinalg_vector_norm_16 ovto_copy_17 ovlinalg_vector_norm_17 ovto_copy_18 ovlinalg_vector_norm_18 ovto_copy_19 ovlinalg_vector_norm_19 ovto_copy_20 ovlinalg_vector_norm_20 ovto_copy_21 ovlinalg_vector_norm_21 ovto_copy_22 ovlinalg_vector_norm_22 ovto_copy_23 ovlinalg_vector_norm_23 ovto_copy_24 ovlinalg_vector_norm_24 ovto_copy_25 ovlinalg_vector_norm_25 ovto_copy_26 ovlinalg_vector_norm_26 ovto_copy_27 ovlinalg_vector_norm_27 ovto_copy_28 ovlinalg_vector_norm_28 ovto_copy_29 ovlinalg_vector_norm_29 ovto_copy_30 ovlinalg_vector_norm_30 ovto_copy_31 ovlinalg_vector_norm_31 ovstack ovto_copy_32 oout
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ocandidate_vto_copy := outside_of_lanes (n := 512) q "candidate_vto_copy" offset fun i => by
      have h : q≠"candidate_vto_copy" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (66 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_1 := outside_of_lanes (n := 512) q "candidate_vto_copy_1" offset fun i => by
      have h : q≠"candidate_vto_copy_1" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (67 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_2 := outside_of_lanes (n := 512) q "candidate_vto_copy_2" offset fun i => by
      have h : q≠"candidate_vto_copy_2" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (68 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_3 := outside_of_lanes (n := 512) q "candidate_vto_copy_3" offset fun i => by
      have h : q≠"candidate_vto_copy_3" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (69 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_4 := outside_of_lanes (n := 512) q "candidate_vto_copy_4" offset fun i => by
      have h : q≠"candidate_vto_copy_4" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (70 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_5 := outside_of_lanes (n := 512) q "candidate_vto_copy_5" offset fun i => by
      have h : q≠"candidate_vto_copy_5" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (71 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_6 := outside_of_lanes (n := 512) q "candidate_vto_copy_6" offset fun i => by
      have h : q≠"candidate_vto_copy_6" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (72 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_7 := outside_of_lanes (n := 512) q "candidate_vto_copy_7" offset fun i => by
      have h : q≠"candidate_vto_copy_7" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (73 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_8 := outside_of_lanes (n := 512) q "candidate_vto_copy_8" offset fun i => by
      have h : q≠"candidate_vto_copy_8" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (74 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_9 := outside_of_lanes (n := 512) q "candidate_vto_copy_9" offset fun i => by
      have h : q≠"candidate_vto_copy_9" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (75 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_10 := outside_of_lanes (n := 512) q "candidate_vto_copy_10" offset fun i => by
      have h : q≠"candidate_vto_copy_10" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (76 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_11 := outside_of_lanes (n := 512) q "candidate_vto_copy_11" offset fun i => by
      have h : q≠"candidate_vto_copy_11" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (77 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_12 := outside_of_lanes (n := 512) q "candidate_vto_copy_12" offset fun i => by
      have h : q≠"candidate_vto_copy_12" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (78 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_13 := outside_of_lanes (n := 512) q "candidate_vto_copy_13" offset fun i => by
      have h : q≠"candidate_vto_copy_13" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (79 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_14 := outside_of_lanes (n := 512) q "candidate_vto_copy_14" offset fun i => by
      have h : q≠"candidate_vto_copy_14" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (80 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_15 := outside_of_lanes (n := 512) q "candidate_vto_copy_15" offset fun i => by
      have h : q≠"candidate_vto_copy_15" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (81 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_16 := outside_of_lanes (n := 512) q "candidate_vto_copy_16" offset fun i => by
      have h : q≠"candidate_vto_copy_16" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (82 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_17 := outside_of_lanes (n := 512) q "candidate_vto_copy_17" offset fun i => by
      have h : q≠"candidate_vto_copy_17" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (83 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_18 := outside_of_lanes (n := 512) q "candidate_vto_copy_18" offset fun i => by
      have h : q≠"candidate_vto_copy_18" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (84 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_19 := outside_of_lanes (n := 512) q "candidate_vto_copy_19" offset fun i => by
      have h : q≠"candidate_vto_copy_19" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (85 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_20 := outside_of_lanes (n := 512) q "candidate_vto_copy_20" offset fun i => by
      have h : q≠"candidate_vto_copy_20" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (86 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_21 := outside_of_lanes (n := 512) q "candidate_vto_copy_21" offset fun i => by
      have h : q≠"candidate_vto_copy_21" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (87 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_22 := outside_of_lanes (n := 512) q "candidate_vto_copy_22" offset fun i => by
      have h : q≠"candidate_vto_copy_22" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (88 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_23 := outside_of_lanes (n := 512) q "candidate_vto_copy_23" offset fun i => by
      have h : q≠"candidate_vto_copy_23" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (89 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_24 := outside_of_lanes (n := 512) q "candidate_vto_copy_24" offset fun i => by
      have h : q≠"candidate_vto_copy_24" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (90 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_25 := outside_of_lanes (n := 512) q "candidate_vto_copy_25" offset fun i => by
      have h : q≠"candidate_vto_copy_25" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (91 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_26 := outside_of_lanes (n := 512) q "candidate_vto_copy_26" offset fun i => by
      have h : q≠"candidate_vto_copy_26" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (92 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_27 := outside_of_lanes (n := 512) q "candidate_vto_copy_27" offset fun i => by
      have h : q≠"candidate_vto_copy_27" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (93 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_28 := outside_of_lanes (n := 512) q "candidate_vto_copy_28" offset fun i => by
      have h : q≠"candidate_vto_copy_28" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (94 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_29 := outside_of_lanes (n := 512) q "candidate_vto_copy_29" offset fun i => by
      have h : q≠"candidate_vto_copy_29" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (95 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_30 := outside_of_lanes (n := 512) q "candidate_vto_copy_30" offset fun i => by
      have h : q≠"candidate_vto_copy_30" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (96 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_31 := outside_of_lanes (n := 512) q "candidate_vto_copy_31" offset fun i => by
      have h : q≠"candidate_vto_copy_31" ∨ offset≠TileShape.linearIndex [512] (i,PUnit.unit) :=
        outside.2 (97 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (98 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_1 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_1" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_1" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (99 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_2 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_2" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_2" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (100 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_3 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_3" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_3" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (101 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_4 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_4" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_4" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (102 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_5 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_5" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_5" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (103 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_6 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_6" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_6" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (104 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_7 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_7" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_7" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (105 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_8 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_8" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_8" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (106 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_9 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_9" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_9" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (107 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_10 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_10" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_10" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (108 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_11 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_11" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_11" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (109 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_12 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_12" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_12" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (110 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_13 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_13" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_13" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (111 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_14 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_14" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_14" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (112 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_15 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_15" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_15" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (113 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_16 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_16" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_16" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (114 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_17 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_17" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_17" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (115 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_18 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_18" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_18" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (116 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_19 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_19" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_19" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (117 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_20 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_20" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_20" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (118 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_21 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_21" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_21" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (119 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_22 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_22" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_22" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (120 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_23 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_23" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_23" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (121 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_24 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_24" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_24" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (122 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_25 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_25" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_25" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (123 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_26 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_26" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_26" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (124 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_27 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_27" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_27" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (125 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_28 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_28" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_28" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (126 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_29 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_29" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_29" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (127 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_30 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_30" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_30" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (128 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vlinalg_vector_norm_31 := outside_of_lanes (n := 1) q "candidate_vlinalg_vector_norm_31" offset fun i => by
      have h : q≠"candidate_vlinalg_vector_norm_31" ∨ offset≠TileShape.linearIndex [1] (i,PUnit.unit) :=
        outside.2 (129 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vstack := outside_of_lanes (n := 32) q "candidate_vstack" offset fun i => by
      have h : q≠"candidate_vstack" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.2 (130 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_32 := outside_of_lanes (n := 32) q "candidate_vto_copy_32" offset fun i => by
      have h : q≠"candidate_vto_copy_32" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.2 (131 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vcat := outside_of_lanes (n := 32) q "candidate_vcat" offset fun i => by
      have h : q≠"candidate_vcat" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.2 (132 : Fin 133) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 32) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [32] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame M seed right q offset ocandidate_vto_copy ocandidate_vto_copy_1 ocandidate_vto_copy_2 ocandidate_vto_copy_3 ocandidate_vto_copy_4 ocandidate_vto_copy_5 ocandidate_vto_copy_6 ocandidate_vto_copy_7 ocandidate_vto_copy_8 ocandidate_vto_copy_9 ocandidate_vto_copy_10 ocandidate_vto_copy_11 ocandidate_vto_copy_12 ocandidate_vto_copy_13 ocandidate_vto_copy_14 ocandidate_vto_copy_15 ocandidate_vto_copy_16 ocandidate_vto_copy_17 ocandidate_vto_copy_18 ocandidate_vto_copy_19 ocandidate_vto_copy_20 ocandidate_vto_copy_21 ocandidate_vto_copy_22 ocandidate_vto_copy_23 ocandidate_vto_copy_24 ocandidate_vto_copy_25 ocandidate_vto_copy_26 ocandidate_vto_copy_27 ocandidate_vto_copy_28 ocandidate_vto_copy_29 ocandidate_vto_copy_30 ocandidate_vto_copy_31 ocandidate_vlinalg_vector_norm ocandidate_vlinalg_vector_norm_1 ocandidate_vlinalg_vector_norm_2 ocandidate_vlinalg_vector_norm_3 ocandidate_vlinalg_vector_norm_4 ocandidate_vlinalg_vector_norm_5 ocandidate_vlinalg_vector_norm_6 ocandidate_vlinalg_vector_norm_7 ocandidate_vlinalg_vector_norm_8 ocandidate_vlinalg_vector_norm_9 ocandidate_vlinalg_vector_norm_10 ocandidate_vlinalg_vector_norm_11 ocandidate_vlinalg_vector_norm_12 ocandidate_vlinalg_vector_norm_13 ocandidate_vlinalg_vector_norm_14 ocandidate_vlinalg_vector_norm_15 ocandidate_vlinalg_vector_norm_16 ocandidate_vlinalg_vector_norm_17 ocandidate_vlinalg_vector_norm_18 ocandidate_vlinalg_vector_norm_19 ocandidate_vlinalg_vector_norm_20 ocandidate_vlinalg_vector_norm_21 ocandidate_vlinalg_vector_norm_22 ocandidate_vlinalg_vector_norm_23 ocandidate_vlinalg_vector_norm_24 ocandidate_vlinalg_vector_norm_25 ocandidate_vlinalg_vector_norm_26 ocandidate_vlinalg_vector_norm_27 ocandidate_vlinalg_vector_norm_28 ocandidate_vlinalg_vector_norm_29 ocandidate_vlinalg_vector_norm_30 ocandidate_vlinalg_vector_norm_31 ocandidate_vstack ocandidate_vto_copy_32 ocandidate_vcat oout

#axiomsClean equivalent

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
