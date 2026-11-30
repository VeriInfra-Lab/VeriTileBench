import bench.pretrain_kernels.tasks.local_triton_router_matmul.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_triton_router_matmul_production.IO

namespace VeriTile.Bench.PretrainKernels.local_triton_router_matmul_production.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_triton_router_matmul.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_triton_router_matmul.SourceGraph.Graph.Carrier
abbrev model (rest : Algebra Carrier) := VeriTile.Bench.PretrainKernels.local_triton_router_matmul.SourceGraph.Graph.model rest
abbrev io := VeriTile.Bench.PretrainKernels.local_triton_router_matmul_production.IO.FP.io Carrier
abbrev admissible := @VeriTile.Bench.PretrainKernels.local_triton_router_matmul_production.IO.FP.admissible Carrier

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource 128 384 2048 else originalSource 128 384 2048

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram io (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.fp32]

theorem equivalent (rest : Algebra Carrier)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change io.InBounds bounds vals at boundedIO
  have hparameter0 : 786432≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [786432] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hparameter1 : 384≤bounds "parameter1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [384] (i,PUnit.unit) < bounds "parameter1" :=
      boundedIO.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput0 : 262144≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 49152≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul : 786432≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [786432] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul_1 : 384≤bounds "vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [384] (i,PUnit.unit) < bounds "vmul_1" :=
      boundedIO.2.2.2 (1 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvaddmm : 49152≤bounds "vaddmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "vaddmm" :=
      boundedIO.2.2.2 (2 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 786432≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [786432] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (3 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul_1 : 384≤bounds "candidate_vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [384] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      boundedIO.2.2.2 (4 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm : 49152≤bounds "candidate_vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "candidate_vmm" :=
      boundedIO.2.2.2 (5 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vadd : 49152≤bounds "candidate_vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [49152] (i,PUnit.unit) < bounds "candidate_vadd" :=
      boundedIO.2.2.2 (6 : Fin 7) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest 128 384 2048 seed) := ⟨originalTrace rest 128 384 2048 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest 128 384 2048 seed) := ⟨candidateTrace rest 128 384 2048 seed⟩
  refine ⟨?_,?_,left.s3,right.s4,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest 128 384 2048 (by decide) (by decide) (by decide) bounds hparameter0 hparameter1 hinput0 hvmul hvmul_1 hvaddmm hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest 128 384 2048 (by decide) (by decide) (by decide) bounds hparameter0 hparameter1 hinput0 hcandidate_vmul hcandidate_vmul_1 hcandidate_vmm hcandidate_vadd hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run rest 128 384 2048 seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run rest 128 384 2048 seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s3.mem "out" (TileShape.linearIndex [49152] j)) =
      mapCell id (right.s4.mem "out" (TileShape.linearIndex [49152] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest 128 384 2048 (by decide) (by decide) seed left right j.1)
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ovmul := outside_of_lanes (n := 786432) q "vmul" offset fun i => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [786432] (i,PUnit.unit) :=
        outside.2 (0 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmul_1 := outside_of_lanes (n := 384) q "vmul_1" offset fun i => by
      have h : q≠"vmul_1" ∨ offset≠TileShape.linearIndex [384] (i,PUnit.unit) :=
        outside.2 (1 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovaddmm := outside_of_lanes (n := 49152) q "vaddmm" offset fun i => by
      have h : q≠"vaddmm" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.2 (2 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 49152) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest 128 384 2048 seed left q offset ovmul ovmul_1 ovaddmm oout
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 786432) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [786432] (i,PUnit.unit) :=
        outside.2 (3 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmul_1 := outside_of_lanes (n := 384) q "candidate_vmul_1" offset fun i => by
      have h : q≠"candidate_vmul_1" ∨ offset≠TileShape.linearIndex [384] (i,PUnit.unit) :=
        outside.2 (4 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm := outside_of_lanes (n := 49152) q "candidate_vmm" offset fun i => by
      have h : q≠"candidate_vmm" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.2 (5 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vadd := outside_of_lanes (n := 49152) q "candidate_vadd" offset fun i => by
      have h : q≠"candidate_vadd" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.2 (6 : Fin 7) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 49152) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [49152] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest 128 384 2048 seed right q offset ocandidate_vmul ocandidate_vmul_1 ocandidate_vmm ocandidate_vadd oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_triton_router_matmul_production.SourceGraph
