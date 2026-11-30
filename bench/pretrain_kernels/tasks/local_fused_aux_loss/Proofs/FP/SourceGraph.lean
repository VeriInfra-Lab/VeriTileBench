import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.PublicIO
import VeriTile.Meta.Disprove
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

def source (candidate : Bool) (rows cols steps : Nat) (q : Rat) : ComputeKernel :=
  if candidate then Kernels.candidate rows cols steps (q : ℝ) else Kernels.original rows cols (q : ℝ)

def job (rest : Algebra Carrier) (q : Rat) (candidate : Bool) (rows cols steps : Nat) : Invocation Carrier :=
  {kernel := source candidate rows cols steps q, backend := model rest q, pids := fun _ => 0}

def pipeline (rest : Algebra Carrier) (q : Rat) (candidate : Bool) (rows cols steps : Nat)
    (allowed : (io rows cols Carrier).Inputs → Prop) (D : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io rows cols Carrier) (fun vals => admissible vals ∧ allowed vals) D where
  jobs := [job rest q candidate rows cols steps]
  outputPrecision := [.fp32]

def counterexample (rest : Algebra Carrier) (q : Rat) (rows cols steps : Nat) : Prop :=
  ∃ vals : (io rows cols Carrier).Inputs, admissible vals ∧
    ∃ bounds initial left right,
      (io rows cols Carrier).InBounds bounds vals ∧
      (io rows cols Carrier).InputCells vals initial ∧
      ScheduleSafe bounds [job rest q Bool.false rows cols steps] initial ∧
      ScheduleSafe bounds [job rest q Bool.true rows cols steps] initial ∧
      runSchedule [job rest q Bool.false rows cols steps] initial = some left ∧
      runSchedule [job rest q Bool.true rows cols steps] initial = some right ∧
      ∃ offset < (1 : Nat), left.mem "out" offset ≠ right.mem "out" offset

theorem output_distinct (q : Rat) (law : ScaleLaw q) :
    Cell.mk .real zero ≠ Cell.mk .real (scaleWord q) := by
  intro same
  have values := congrArg (Cell.read .real) same
  simp only [Cell.read_same] at values
  exact law.nonzeroWord values.symm

theorem witness_outputs (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (tail cols steps : Nat)
    (positive : 0 < steps) :
    ∃ left right,
      ScheduleSafe (witnessBounds (tail+3) (cols+1)) [job rest q Bool.false (tail+3) (cols+1) steps] (witnessState (cols+1)) ∧
      ScheduleSafe (witnessBounds (tail+3) (cols+1)) [job rest q Bool.true (tail+3) (cols+1) steps] (witnessState (cols+1)) ∧
      runSchedule [job rest q Bool.false (tail+3) (cols+1) steps] (witnessState (cols+1)) = some left ∧
      runSchedule [job rest q Bool.true (tail+3) (cols+1) steps] (witnessState (cols+1)) = some right ∧
      left.mem "out" 0 = Cell.mk .real zero ∧ right.mem "out" 0 = Cell.mk .real (scaleWord q) := by
  let M := model rest q
  let w := witnessState (cols+1)
  let b := witnessBounds (tail+3) (cols+1)
  let known := bounds_sufficient (tail+3) (cols+1)
  let data := witness_data (tail+3) (cols+1)
  let left := originalExecution M (tail+3) (cols+1) (q : ℝ) w
  let right := candidateExecution rest q law tail cols steps positive b known w data
  have safeLeft := original_safe M (tail+3) (cols+1) (q : ℝ) w b known
  refine ⟨left.val, right.val, ?_, ?_, ?_, ?_, ?_, right.property.2.2⟩
  · rw [scheduleSafe_singleton]
    exact safeLeft
  · rw [scheduleSafe_singleton]
    exact right.property.2.1
  · rw [runSchedule_singleton]
    exact left.property
  · rw [runSchedule_singleton]
    exact right.property.1
  · exact (original_cell M (tail+3) (cols+1) (q : ℝ) w).trans
      (congrArg (Cell.mk .real) (original_scalar_zero rest q tail (cols+1) w data law))

theorem counterexample_witness (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (tail cols steps : Nat)
    (positive : 0 < steps) : counterexample rest q (tail+3) (cols+1) steps := by
  obtain ⟨left, right, safeL, safeR, runL, runR, cellL, cellR⟩ :=
    witness_outputs rest q law tail cols steps positive
  refine ⟨witnessVals (tail+3) (cols+1), admissible_witness _ _, witnessBounds _ _, witnessState (cols+1),
    left, right, witness_in_bounds _ _, witness_input_cells _ _, safeL, safeR,
    runL, runR, 0, by decide, ?_⟩
  rw [cellL, cellR]
  exact output_distinct q law

refutation inequivalent (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q) (tail cols steps : Nat)
    (positive : 0 < steps) (D : FP.Guarded.Domain Carrier) (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest q Bool.false (tail+3) (cols+1) steps (fun _ => True) D ≡[R]
      pipeline rest q Bool.true (tail+3) (cols+1) steps (fun _ => True) D := by
  intro equivalent
  obtain ⟨left, right, _, _, runL, runR, cellL, cellR⟩ := witness_outputs rest q law tail cols steps positive
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest q Bool.false (tail+3) (cols+1) steps (fun _ => True) D)
    (pipeline rest q Bool.true (tail+3) (cols+1) steps (fun _ => True) D)
    R equivalent (witnessVals _ _) ⟨admissible_witness _ _, trivial⟩ (witnessBounds _ _)
    (witness_in_bounds _ _) (witnessState (cols+1)) (witness_input_cells _ _)
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline, runL, runR, Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (0 : Fin 1)) ((0 : Fin 1), PUnit.unit)
  simp only [io, if_pos trivial] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [cellL, cellR] at cells
  simp only [mapCell, mapValue, id_eq] at cells
  exact output_distinct q law cells

#axiomsClean output_distinct
#axiomsClean witness_outputs
#axiomsClean counterexample_witness
#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
