import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.FlowSplit
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.IO

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

abbrev interface (α : Type) := VeriTile.Bench.PretrainKernels.local_mlp_fc1_wgrad.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_mlp_fc1_wgrad.IO.FP.admissible α

def launch (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel := source candidate, backend := profile rest, pids := fun _ => 0}

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (interface Carrier).Inputs → Prop) (D : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun vals=>admissible vals ∧ allowed vals) D where
  jobs := [launch rest candidate]
  outputPrecision := [.bf16]

/-- Each returned row of the packed gradient dot preserves the original ordered products.
The complete schedules agree on every observed output cell and preserve the exterior frame. -/
theorem equivalent (rest : Algebra Carrier) (allowed : (interface Carrier).Inputs → Prop)
    (D : FP.Guarded.Domain Carrier) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed D ≡[R] pipeline rest Bool.true allowed D := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (interface Carrier).InBounds bounds vals at boundedIO
  have h_parameter0 : 12582912≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_parameter1 : 12582912≤bounds "parameter1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "parameter1" :=
      boundedIO.2.1 (1 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_parameter2 : 12582912≤bounds "parameter2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "parameter2" :=
      boundedIO.2.1 (2 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_input0 : 524288≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (3 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_input1 : 524288≤bounds "input1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input1" :=
      boundedIO.2.1 (4 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_out : 12582912≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmul : 12582912≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmul_1 : 12582912≤bounds "vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmul_1" :=
      boundedIO.2.2.2 (1 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmul_2 : 12582912≤bounds "vmul_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmul_2" :=
      boundedIO.2.2.2 (2 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmm : 1572864≤bounds "vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vmm" :=
      boundedIO.2.2.2 (3 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmm_1 : 1572864≤bounds "vmm_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vmm_1" :=
      boundedIO.2.2.2 (4 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vto_copy : 1572864≤bounds "vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vto_copy" :=
      boundedIO.2.2.2 (5 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vto_copy_1 : 1572864≤bounds "vto_copy_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vto_copy_1" :=
      boundedIO.2.2.2 (6 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmm_3 : 1572864≤bounds "vmm_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vmm_3" :=
      boundedIO.2.2.2 (7 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vto_copy_3 : 1572864≤bounds "vto_copy_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vto_copy_3" :=
      boundedIO.2.2.2 (8 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmul_4 : 1572864≤bounds "vmul_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vmul_4" :=
      boundedIO.2.2.2 (9 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vsilu_backward : 1572864≤bounds "vsilu_backward" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vsilu_backward" :=
      boundedIO.2.2.2 (10 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vto_copy_4 : 1572864≤bounds "vto_copy_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "vto_copy_4" :=
      boundedIO.2.2.2 (11 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_vmm_4 : 12582912≤bounds "vmm_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmm_4" :=
      boundedIO.2.2.2 (12 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul : 12582912≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (13 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul_1 : 12582912≤bounds "candidate_vmul_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "candidate_vmul_1" :=
      boundedIO.2.2.2 (14 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul_2 : 12582912≤bounds "candidate_vmul_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "candidate_vmul_2" :=
      boundedIO.2.2.2 (15 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vcat : 25165824≤bounds "candidate_vcat" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [25165824] (i,PUnit.unit) < bounds "candidate_vcat" :=
      boundedIO.2.2.2 (16 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmm : 3145728≤bounds "candidate_vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [3145728] (i,PUnit.unit) < bounds "candidate_vmm" :=
      boundedIO.2.2.2 (17 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vto_copy : 1572864≤bounds "candidate_vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vto_copy" :=
      boundedIO.2.2.2 (18 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vsilu : 1572864≤bounds "candidate_vsilu" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vsilu" :=
      boundedIO.2.2.2 (19 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vto_copy_1 : 1572864≤bounds "candidate_vto_copy_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vto_copy_1" :=
      boundedIO.2.2.2 (20 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmm_2 : 1572864≤bounds "candidate_vmm_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vmm_2" :=
      boundedIO.2.2.2 (21 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vto_copy_3 : 1572864≤bounds "candidate_vto_copy_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vto_copy_3" :=
      boundedIO.2.2.2 (22 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul_4 : 1572864≤bounds "candidate_vmul_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vmul_4" :=
      boundedIO.2.2.2 (23 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmul_5 : 1572864≤bounds "candidate_vmul_5" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vmul_5" :=
      boundedIO.2.2.2 (24 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vto_copy_4 : 1572864≤bounds "candidate_vto_copy_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vto_copy_4" :=
      boundedIO.2.2.2 (25 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vsilu_backward : 1572864≤bounds "candidate_vsilu_backward" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vsilu_backward" :=
      boundedIO.2.2.2 (26 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vto_copy_5 : 1572864≤bounds "candidate_vto_copy_5" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "candidate_vto_copy_5" :=
      boundedIO.2.2.2 (27 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vcat_1 : 3145728≤bounds "candidate_vcat_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [3145728] (i,PUnit.unit) < bounds "candidate_vcat_1" :=
      boundedIO.2.2.2 (28 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have h_candidate_vmm_3 : 25165824≤bounds "candidate_vmm_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [25165824] (i,PUnit.unit) < bounds "candidate_vmm_3" :=
      boundedIO.2.2.2 (29 : Fin 30) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h

  let seed := (launch rest Bool.false).initial initial
  obtain ⟨left⟩ : Nonempty (TraceOriginal rest seed) := ⟨traceOriginal rest seed⟩
  obtain ⟨right⟩ : Nonempty (TraceCandidate rest seed) := ⟨traceCandidate rest seed⟩
  refine ⟨?_,?_,left.s13,right.s17,?_,?_,?_,?_,?_⟩
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,launch]
    exact traceSafeOriginal rest seed left bounds h_parameter0 h_vmul h_parameter1 h_vmul_1 h_parameter2 h_vmul_2 h_input0 h_vmm h_vmm_1 h_vto_copy h_vto_copy_1 h_input1 h_vmm_3 h_vto_copy_3 h_vmul_4 h_vsilu_backward h_vto_copy_4 h_vmm_4 h_out
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,launch]
    exact traceSafeCandidate rest seed right bounds h_parameter0 h_candidate_vmul h_parameter1 h_candidate_vmul_1 h_parameter2 h_candidate_vmul_2 h_candidate_vcat h_input0 h_candidate_vmm h_candidate_vto_copy h_candidate_vsilu h_candidate_vto_copy_1 h_input1 h_candidate_vmm_2 h_candidate_vto_copy_3 h_candidate_vmul_4 h_candidate_vmul_5 h_candidate_vto_copy_4 h_candidate_vsilu_backward h_candidate_vto_copy_5 h_candidate_vcat_1 h_candidate_vmm_3 h_out
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,launch] using
      runOriginal rest seed left
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,runSchedule_singleton,Invocation.run,FP.Structural.exec,launch] using
      runCandidate rest seed right
  · intro o j _
    have unique : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s13.mem "out" (TileShape.linearIndex [12582912] j)) =
      mapCell id (right.s17.mem "out" (TileShape.linearIndex [12582912] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (trace_outputs rest seed left right j.1)
  · intro q offset outside
    change (interface Carrier).Outside vals q offset at outside
    have o_vmul := outside_of_lanes (n := 12582912) q "vmul" offset fun j => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (0 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmul_1 := outside_of_lanes (n := 12582912) q "vmul_1" offset fun j => by
      have h : q≠"vmul_1" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (1 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmul_2 := outside_of_lanes (n := 12582912) q "vmul_2" offset fun j => by
      have h : q≠"vmul_2" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (2 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmm := outside_of_lanes (n := 1572864) q "vmm" offset fun j => by
      have h : q≠"vmm" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (3 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmm_1 := outside_of_lanes (n := 1572864) q "vmm_1" offset fun j => by
      have h : q≠"vmm_1" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (4 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vto_copy := outside_of_lanes (n := 1572864) q "vto_copy" offset fun j => by
      have h : q≠"vto_copy" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (5 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vto_copy_1 := outside_of_lanes (n := 1572864) q "vto_copy_1" offset fun j => by
      have h : q≠"vto_copy_1" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (6 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmm_3 := outside_of_lanes (n := 1572864) q "vmm_3" offset fun j => by
      have h : q≠"vmm_3" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (7 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vto_copy_3 := outside_of_lanes (n := 1572864) q "vto_copy_3" offset fun j => by
      have h : q≠"vto_copy_3" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (8 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmul_4 := outside_of_lanes (n := 1572864) q "vmul_4" offset fun j => by
      have h : q≠"vmul_4" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (9 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vsilu_backward := outside_of_lanes (n := 1572864) q "vsilu_backward" offset fun j => by
      have h : q≠"vsilu_backward" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (10 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vto_copy_4 := outside_of_lanes (n := 1572864) q "vto_copy_4" offset fun j => by
      have h : q≠"vto_copy_4" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (11 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_vmm_4 := outside_of_lanes (n := 12582912) q "vmm_4" offset fun j => by
      have h : q≠"vmm_4" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (12 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_out := outside_of_lanes (n := 12582912) q "out" offset fun j => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      traceFrameOriginal rest seed left q offset o_vmul o_vmul_1 o_vmul_2 o_vmm o_vmm_1 o_vto_copy o_vto_copy_1 o_vmm_3 o_vto_copy_3 o_vmul_4 o_vsilu_backward o_vto_copy_4 o_vmm_4 o_out
  · intro q offset outside
    change (interface Carrier).Outside vals q offset at outside
    have o_candidate_vmul := outside_of_lanes (n := 12582912) q "candidate_vmul" offset fun j => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (13 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmul_1 := outside_of_lanes (n := 12582912) q "candidate_vmul_1" offset fun j => by
      have h : q≠"candidate_vmul_1" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (14 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmul_2 := outside_of_lanes (n := 12582912) q "candidate_vmul_2" offset fun j => by
      have h : q≠"candidate_vmul_2" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.2 (15 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vcat := outside_of_lanes (n := 25165824) q "candidate_vcat" offset fun j => by
      have h : q≠"candidate_vcat" ∨ offset≠TileShape.linearIndex [25165824] (j,PUnit.unit) :=
        outside.2 (16 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmm := outside_of_lanes (n := 3145728) q "candidate_vmm" offset fun j => by
      have h : q≠"candidate_vmm" ∨ offset≠TileShape.linearIndex [3145728] (j,PUnit.unit) :=
        outside.2 (17 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vto_copy := outside_of_lanes (n := 1572864) q "candidate_vto_copy" offset fun j => by
      have h : q≠"candidate_vto_copy" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (18 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vsilu := outside_of_lanes (n := 1572864) q "candidate_vsilu" offset fun j => by
      have h : q≠"candidate_vsilu" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (19 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vto_copy_1 := outside_of_lanes (n := 1572864) q "candidate_vto_copy_1" offset fun j => by
      have h : q≠"candidate_vto_copy_1" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (20 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmm_2 := outside_of_lanes (n := 1572864) q "candidate_vmm_2" offset fun j => by
      have h : q≠"candidate_vmm_2" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (21 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vto_copy_3 := outside_of_lanes (n := 1572864) q "candidate_vto_copy_3" offset fun j => by
      have h : q≠"candidate_vto_copy_3" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (22 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmul_4 := outside_of_lanes (n := 1572864) q "candidate_vmul_4" offset fun j => by
      have h : q≠"candidate_vmul_4" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (23 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmul_5 := outside_of_lanes (n := 1572864) q "candidate_vmul_5" offset fun j => by
      have h : q≠"candidate_vmul_5" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (24 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vto_copy_4 := outside_of_lanes (n := 1572864) q "candidate_vto_copy_4" offset fun j => by
      have h : q≠"candidate_vto_copy_4" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (25 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vsilu_backward := outside_of_lanes (n := 1572864) q "candidate_vsilu_backward" offset fun j => by
      have h : q≠"candidate_vsilu_backward" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (26 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vto_copy_5 := outside_of_lanes (n := 1572864) q "candidate_vto_copy_5" offset fun j => by
      have h : q≠"candidate_vto_copy_5" ∨ offset≠TileShape.linearIndex [1572864] (j,PUnit.unit) :=
        outside.2 (27 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vcat_1 := outside_of_lanes (n := 3145728) q "candidate_vcat_1" offset fun j => by
      have h : q≠"candidate_vcat_1" ∨ offset≠TileShape.linearIndex [3145728] (j,PUnit.unit) :=
        outside.2 (28 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_candidate_vmm_3 := outside_of_lanes (n := 25165824) q "candidate_vmm_3" offset fun j => by
      have h : q≠"candidate_vmm_3" ∨ offset≠TileShape.linearIndex [25165824] (j,PUnit.unit) :=
        outside.2 (29 : Fin 30) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have o_out := outside_of_lanes (n := 12582912) q "out" offset fun j => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [12582912] (j,PUnit.unit) :=
        outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      traceFrameCandidate rest seed right q offset o_candidate_vmul o_candidate_vmul_1 o_candidate_vmul_2 o_candidate_vcat o_candidate_vmm o_candidate_vto_copy o_candidate_vsilu o_candidate_vto_copy_1 o_candidate_vmm_2 o_candidate_vto_copy_3 o_candidate_vmul_4 o_candidate_vmul_5 o_candidate_vto_copy_4 o_candidate_vsilu_backward o_candidate_vto_copy_5 o_candidate_vcat_1 o_candidate_vmm_3 o_out

#axiomsClean equivalent
end
end VeriTile.Triton.FP.MLPBackwardFC1
