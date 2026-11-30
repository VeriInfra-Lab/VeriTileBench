import bench.bug_detection.tasks.ben_rope_complex.Contract
import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.ben_rope_complex.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open FP.Structural
open scoped VeriTile.Spec

abbrev Rules := Spec.Assumptions FP.GuardedFragment

/-- Primitive numerical models are explicit. No whole-program callback runs. -/
def original {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

def inequivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  ¬ equivalenceProblem M N Allowed D R

/-- An exact output/interface mismatch is separate from refuting ≡[R]. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < 16*16*128, left.mem "out" offset ≠ right.mem "out" offset

open VeriTile.Triton.FP.RotaryPair (Carrier offset matrix_bound)
open VeriTile.Triton.FP.RopeComplex
set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

namespace SourceProof

theorem original_instance : Kernels.original=source Bool.false 256 16 := by rfl
theorem candidate_instance : Kernels.candidate=source Bool.true 256 16 := by rfl

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (IO.FP.io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (IO.FP.io Carrier) (fun vals=>IO.FP.admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate 256 16, backend := model rest, pids := fun _ => 0}]
  outputPrecision := [.bf16]

theorem bound_of_lanes (count limit : Nat) (h : ∀ i : Fin count, i.val < limit) :
    count ≤ limit := by
  by_contra outside
  exact Nat.lt_irrefl limit (h ⟨limit,Nat.lt_of_not_ge outside⟩)

theorem bounds_from_io {vals : (IO.FP.io Carrier).Inputs} {bounds : RegionName → Nat}
    (h : (IO.FP.io Carrier).InBounds bounds vals) :
    32768≤bounds "q" ∧ 32768≤bounds "out" := by
  constructor
  · apply bound_of_lanes
    intro i
    have bound : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "q" := h.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using bound
  · apply bound_of_lanes
    intro i
    have bound : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "out" := h.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using bound

theorem frame_from_io {vals : (IO.FP.io Carrier).Inputs} {region : RegionName} {off : Nat}
    (out : (IO.FP.io Carrier).Outside vals region off) :
    region ≠ "out" ∨ ∀ i : TileIndex [256,128], off ≠ offset i := by
  by_cases inside : off<32768
  · let i : TileIndex [32768] := (⟨off,inside⟩,PUnit.unit)
    have lane : region ≠ "out" ∨ off ≠ TileShape.linearIndex [32768] i := out.1 (0 : Fin 1) i trivial
    have addr : TileShape.linearIndex [32768] i = off := by
      simp [i,TileShape.linearIndex,TileShape.product]
    rw [addr] at lane
    exact Or.inl (lane.resolve_right (not_not_intro rfl))
  · right
    intro i equal
    have h : offset i < 32768 := matrix_bound i.1 i.2.1
    omega

theorem selected_equivalent (rest : Algebra Carrier)
    (allowed : (IO.FP.io Carrier).Inputs → Prop) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    pipeline rest Bool.false allowed D ≡[R] pipeline rest Bool.true allowed D := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals admissible bounds boundedIO initial input
  obtain ⟨hq,hout⟩ := bounds_from_io boundedIO
  let call : Invocation Carrier := {kernel := source Bool.false 256 16, backend := model rest, pids := fun _ => 0}
  let seed := call.initial initial
  obtain ⟨left,right,leftRun,rightRun,memory,frames⟩ := run_pair rest 256 16 seed
  refine ⟨?_,?_,left,right,?_,?_,?_,?_,?_⟩
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,
      scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact safe (model rest) Bool.false 256 16 bounds hq hout seed
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,
      scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact safe (model rest) Bool.true 256 16 bounds hq hout seed
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,
      runSchedule_singleton, Invocation.run, FP.Structural.exec] using leftRun
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO,
      runSchedule_singleton, Invocation.run, FP.Structural.exec] using rightRun
  · intro o j _
    let address := (IO.FP.io Carrier).write o vals j
    let region := ((IO.FP.io Carrier).outputs[o]).buf
    exact congrArg (mapCell id) (congrFun (congrFun memory region) address)
  · intro region off exterior
    exact (frames region off (frame_from_io exterior)).1.trans
      (congrFun (congrFun (Invocation.initial_mem call initial) region) off)
  · intro region off exterior
    exact (frames region off (frame_from_io exterior)).2.trans
      (congrFun (congrFun (Invocation.initial_mem call initial) region) off)

end SourceProof

/-- The two full rotations are equivalent in the nearest-even software
profile. Moving the negation across multiplication preserves the
subtraction, including signed zeros, infinities and canonical NaNs. -/
specification fp_equivalence (rest : Algebra Carrier)
    (Allowed : (IO.FP.io Carrier).Inputs → Prop) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest) (model rest) Allowed D R := by
  exact SourceProof.selected_equivalent rest Allowed D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.bounds_from_io
#axiomsClean SourceProof.frame_from_io
#axiomsClean SourceProof.selected_equivalent
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.BugDetection.ben_rope_complex.FixedModel
