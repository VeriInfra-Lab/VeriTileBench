import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.IO

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph.Carrier
abbrev model (rest : Algebra Carrier) := VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph.Graph.model rest
abbrev io := VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.IO.FP.io Carrier
abbrev admissible := @VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.IO.FP.admissible Carrier

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource 256 2048 2048 else originalSource 256 2048 2048

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram io (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

theorem equivalent (rest : Algebra Carrier)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change io.InBounds bounds vals at boundedIO
  have hparameter0 : 4194304≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4194304] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hparameter1 : 2048≤bounds "parameter1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2048] (i,PUnit.unit) < bounds "parameter1" :=
      boundedIO.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput0 : 524288≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 524288≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul : 4194304≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4194304] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul_1 : 2048≤bounds "vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2048] (i,PUnit.unit) < bounds "vmul_1" :=
      boundedIO.2.2.2 (1 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvaddmm : 524288≤bounds "vaddmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vaddmm" :=
      boundedIO.2.2.2 (2 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 4194304≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4194304] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (3 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul_1 : 2048≤bounds "candidate_vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2048] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      boundedIO.2.2.2 (4 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm : 524288≤bounds "candidate_vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmm" :=
      boundedIO.2.2.2 (5 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vto_copy : 2048≤bounds "candidate_vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2048] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      boundedIO.2.2.2 (6 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vadd : 524288≤bounds "candidate_vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vadd" :=
      boundedIO.2.2.2 (7 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vto_copy_1 : 524288≤bounds "candidate_vto_copy_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_1" :=
      boundedIO.2.2.2 (8 : Fin 9) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest 256 2048 2048 seed) := ⟨originalTrace rest 256 2048 2048 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest 256 2048 2048 seed) := ⟨candidateTrace rest 256 2048 2048 seed⟩
  refine ⟨?_,?_,left.s3,right.s6,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest bounds hparameter0 hparameter1 hinput0 hvmul hvmul_1 hvaddmm hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest bounds hparameter0 hparameter1 hinput0 hcandidate_vmul hcandidate_vmul_1 hcandidate_vmm hcandidate_vto_copy hcandidate_vadd hcandidate_vto_copy_1 hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run rest seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run rest seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s3.mem "out" (TileShape.linearIndex [524288] j)) =
      mapCell id (right.s6.mem "out" (TileShape.linearIndex [524288] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest 256 2048 2048 (by decide) (by decide) seed left right j.1)
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ovmul := outside_of_lanes (n := 4194304) q "vmul" offset fun i => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [4194304] (i,PUnit.unit) :=
        outside.2 (0 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmul_1 := outside_of_lanes (n := 2048) q "vmul_1" offset fun i => by
      have h : q≠"vmul_1" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (1 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovaddmm := outside_of_lanes (n := 524288) q "vaddmm" offset fun i => by
      have h : q≠"vaddmm" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (2 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 524288) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest 256 2048 2048 seed left q offset ovmul ovmul_1 ovaddmm oout
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 4194304) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [4194304] (i,PUnit.unit) :=
        outside.2 (3 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmul_1 := outside_of_lanes (n := 2048) q "candidate_vmul_1" offset fun i => by
      have h : q≠"candidate_vmul_1" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (4 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm := outside_of_lanes (n := 524288) q "candidate_vmm" offset fun i => by
      have h : q≠"candidate_vmm" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (5 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy := outside_of_lanes (n := 2048) q "candidate_vto_copy" offset fun i => by
      have h : q≠"candidate_vto_copy" ∨ offset≠TileShape.linearIndex [2048] (i,PUnit.unit) :=
        outside.2 (6 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vadd := outside_of_lanes (n := 524288) q "candidate_vadd" offset fun i => by
      have h : q≠"candidate_vadd" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (7 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vto_copy_1 := outside_of_lanes (n := 524288) q "candidate_vto_copy_1" offset fun i => by
      have h : q≠"candidate_vto_copy_1" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (8 : Fin 9) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 524288) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest 256 2048 2048 seed right q offset ocandidate_vmul ocandidate_vmul_1 ocandidate_vmm ocandidate_vto_copy ocandidate_vadd ocandidate_vto_copy_1 oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.SourceGraph
