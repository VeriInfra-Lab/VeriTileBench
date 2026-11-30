import bench.pretrain_kernels.tasks.local_muon_syrk_gram.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_muon_syrk_gram.IO

namespace VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.Carrier
abbrev model (rest : Algebra Carrier) := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model rest
abbrev io := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.IO.FP.io Carrier
abbrev admissible := @VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.IO.FP.admissible Carrier

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource 1544 520 else originalSource 1544 520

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
  have hinput0 : 2408640≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2408640] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 7151808≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [7151808] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvbmm : 7151808≤bounds "vbmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [7151808] (i,PUnit.unit) < bounds "vbmm" :=
      boundedIO.2.2.2 (0 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vbmm : 7151808≤bounds "candidate_vbmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [7151808] (i,PUnit.unit) < bounds "candidate_vbmm" :=
      boundedIO.2.2.2 (1 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 7151808≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [7151808] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (2 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vle : 2383936≤bounds "candidate_vle" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2383936] (i,PUnit.unit) < bounds "candidate_vle" :=
      boundedIO.2.2.2 (3 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vwhere : 7151808≤bounds "candidate_vwhere" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [7151808] (i,PUnit.unit) < bounds "candidate_vwhere" :=
      boundedIO.2.2.2 (4 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest 1544 520 seed) := ⟨originalTrace rest 1544 520 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest 1544 520 seed) := ⟨candidateTrace rest 1544 520 seed⟩
  refine ⟨?_,?_,left.s1,right.s4,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest 1544 520 (by decide) (by decide) bounds hinput0 hvbmm hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest 1544 520 (by decide) (by decide) bounds hinput0 hcandidate_vbmm hcandidate_vmul hcandidate_vle hcandidate_vwhere hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run rest 1544 520 seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run rest 1544 520 seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s1.mem "out" (TileShape.linearIndex [7151808] j)) =
      mapCell id (right.s4.mem "out" (TileShape.linearIndex [7151808] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest 1544 520 (by decide) seed left right j.1)
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ovbmm := outside_of_lanes (n := 7151808) q "vbmm" offset fun i => by
      have h : q≠"vbmm" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.2 (0 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 7151808) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest 1544 520 seed left q offset ovbmm oout
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ocandidate_vbmm := outside_of_lanes (n := 7151808) q "candidate_vbmm" offset fun i => by
      have h : q≠"candidate_vbmm" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.2 (1 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmul := outside_of_lanes (n := 7151808) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.2 (2 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vle := outside_of_lanes (n := 2383936) q "candidate_vle" offset fun i => by
      have h : q≠"candidate_vle" ∨ offset≠TileShape.linearIndex [2383936] (i,PUnit.unit) :=
        outside.2 (3 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vwhere := outside_of_lanes (n := 7151808) q "candidate_vwhere" offset fun i => by
      have h : q≠"candidate_vwhere" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.2 (4 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 7151808) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [7151808] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest 1544 520 seed right q offset ocandidate_vbmm ocandidate_vmul ocandidate_vle ocandidate_vwhere oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph
