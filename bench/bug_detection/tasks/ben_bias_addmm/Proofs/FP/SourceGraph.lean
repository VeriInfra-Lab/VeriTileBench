import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
namespace VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals=>admissible vals ∧ allowed vals) domain where
  jobs := [{kernel:=source candidate,backend:=model rest,pids:=fun _=>0}]
  outputPrecision := [.bf16]

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel:=source candidate,backend:=model rest,pids:=fun _=>0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · apply original_safe
    all_goals simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core]
  · apply candidate_safe
    all_goals simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core]

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel:=source Bool.false,backend:=model rest,pids:=fun _=>0}] witnessState=some left ∧
      runSchedule [{kernel:=source Bool.true,backend:=model rest,pids:=fun _=>0}] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 oneWord) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 nextWord) := by
  refine ⟨(originalExecution rest 16 2048 2048 witnessState).val,
    (candidateExecution rest 16 2048 2048 witnessState).val,?_,?_,original_output rest,candidate_output rest⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,Invocation.initial,witnessState] using
      (originalExecution rest 16 2048 2048 witnessState).property
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,Invocation.initial,witnessState] using
      (candidateExecution rest 16 2048 2048 witnessState).property

refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _=>True) domain ≡[R] pipeline rest Bool.true (fun _=>True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false (fun _=>True) domain) (pipeline rest Bool.true (fun _=>True) domain)
    R equivalent witnessVals ⟨trivial,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (0 : Fin 1)) ((0 : Fin 32768),PUnit.unit)
  simp only [io,VeriTile.Bench.BugDetection.ben_bias_addmm.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_bias_addmm.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells
#axiomsClean witness_safe
#axiomsClean witness_outputs
#axiomsClean inequivalent
end
end VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
