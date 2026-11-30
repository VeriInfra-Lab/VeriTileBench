import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_triton_router_cast_a7b.IO

namespace VeriTile.Bench.PretrainKernels.local_triton_router_cast_a7b.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev model {α : Type} (M : Algebra α) : Algebra α := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_triton_router_cast_a7b.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_triton_router_cast_a7b.IO.FP.admissible α
def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource 128 384 3328 else originalSource 128 384 3328

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (io α) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model M,pids := fun _ => 0}]
  outputPrecision := [.fp32]

/-- Full safe successful typed IO equivalence with the canonical task IO.
The selected dot model widens each BF16 operand before the same ordered FP32
scalar reduction. No input restriction or numerical rewrite assumption is added. -/
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (io α).InBounds bounds vals at boundedIO
  have hparameter0 : 1277952≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1277952] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput0 : 425984≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [425984] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (1 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 49152≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul : 1277952≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1277952] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy : 425984≤bounds "vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [425984] (i,PUnit.unit) < bounds "vto_copy" :=
      boundedIO.2.2.2 (1 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy_1 : 1277952≤bounds "vto_copy_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1277952] (i,PUnit.unit) < bounds "vto_copy_1" :=
      boundedIO.2.2.2 (2 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmm : 49152≤bounds "vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "vmm" :=
      boundedIO.2.2.2 (3 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 1277952≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1277952] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (4 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm : 49152≤bounds "candidate_vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "candidate_vmm" :=
      boundedIO.2.2.2 (5 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation α := {kernel := source Bool.false,backend := model M,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace M 128 384 3328 seed) := ⟨originalTrace M 128 384 3328 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace M 128 384 3328 seed) := ⟨candidateTrace M 128 384 3328 seed⟩
  refine ⟨?_,?_,left.s4,right.s2,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe M 128 384 3328 (by decide) (by decide) (by decide) bounds hparameter0 hinput0 hvmul hvto_copy hvto_copy_1 hvmm hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe M 128 384 3328 (by decide) (by decide) (by decide) bounds hparameter0 hinput0 hcandidate_vmul hcandidate_vmm hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run M 128 384 3328 seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run M 128 384 3328 seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s4.mem "out" (TileShape.linearIndex [49152] j)) =
      mapCell id (right.s2.mem "out" (TileShape.linearIndex [49152] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (trace_same_output M 128 384 3328 seed left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ovmul := outside_of_lanes (n := 1277952) q "vmul" offset fun i => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [1277952] (i,PUnit.unit) :=
        outside.2 (0 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy := outside_of_lanes (n := 425984) q "vto_copy" offset fun i => by
      have h : q≠"vto_copy" ∨ offset≠TileShape.linearIndex [425984] (i,PUnit.unit) :=
        outside.2 (1 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_1 := outside_of_lanes (n := 1277952) q "vto_copy_1" offset fun i => by
      have h : q≠"vto_copy_1" ∨ offset≠TileShape.linearIndex [1277952] (i,PUnit.unit) :=
        outside.2 (2 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmm := outside_of_lanes (n := 49152) q "vmm" offset fun i => by
      have h : q≠"vmm" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.2 (3 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 49152) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame M 128 384 3328 seed left q offset ovmul ovto_copy ovto_copy_1 ovmm oout
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 1277952) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [1277952] (i,PUnit.unit) :=
        outside.2 (4 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm := outside_of_lanes (n := 49152) q "candidate_vmm" offset fun i => by
      have h : q≠"candidate_vmm" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.2 (5 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 49152) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame M 128 384 3328 seed right q offset ocandidate_vmul ocandidate_vmm oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_triton_router_cast_a7b.SourceGraph
