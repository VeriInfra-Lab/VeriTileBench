import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.WitnessIO
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Safety
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel :=
  if candidate then VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.Kernels.candidate
  else VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.Kernels.original

def job (rest : Algebra Carrier) (candidate : Bool) : Invocation Carrier :=
  {kernel:=source candidate,backend:=model rest,pids:=fun _=>0}

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (interface Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (interface Carrier) (fun vals=>admissible vals ∧ allowed vals) domain where
  jobs := [job rest candidate]
  outputPrecision := [.bf16]

theorem executions_on_trace (rest : Algebra Carrier)
    (old : OriginalTrace rest ((job rest Bool.false).initial witnessState))
    (revised : CandidateTrace rest ((job rest Bool.false).initial witnessState)) :
    ScheduleSafe witnessBounds [job rest Bool.false] witnessState ∧
    ScheduleSafe witnessBounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" 1=posStorage ∧ right.mem "out" 1=negStorage := by
  let seed := (job rest Bool.false).initial witnessState
  have shape := capacities witnessBounds witnessVals witness_bounded
  have samples : SampleInputs seed := seed_sample (job rest Bool.false)
  have oldWords := original_sample rest seed old samples
  refine ⟨?_,?_,old.s31,revised.s20,?_,?_,oldWords.output ⟨1,by decide⟩,?_⟩
  · rw [scheduleSafe_singleton]
    exact original_safe rest witnessBounds shape seed old oldWords
  · rw [scheduleSafe_singleton]
    exact candidate_safe rest witnessBounds shape seed revised
  · rw [runSchedule_singleton]
    exact original_run rest seed old
  · rw [runSchedule_singleton]
    exact candidate_run rest seed revised
  · have word := candidate_sample rest seed revised samples ⟨1,by decide⟩
    simpa only [if_neg (by decide : ¬ (1:Nat)%1024=0)] using word

open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation

theorem witness_executions (rest : Algebra Carrier) :
    ScheduleSafe witnessBounds [job rest Bool.false] witnessState ∧
    ScheduleSafe witnessBounds [job rest Bool.true] witnessState ∧
    ∃ left right, runSchedule [job rest Bool.false] witnessState=some left ∧
      runSchedule [job rest Bool.true] witnessState=some right ∧
      left.mem "out" 1=posStorage ∧ right.mem "out" 1=negStorage :=
  executions_on_trace rest (originalTrace rest ((job rest Bool.false).initial witnessState))
    (candidateTrace rest ((job rest Bool.false).initial witnessState))

refutation inequivalent (rest : Algebra Carrier)
    (domain : FP.Guarded.Domain Carrier) (rules : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _=>True) domain ≡[rules]
      pipeline rest Bool.true (fun _=>True) domain := by
  intro proof
  obtain ⟨_,_,left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_executions rest
  have observed := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (pipeline rest Bool.false (fun _=>True) domain) (pipeline rest Bool.true (fun _=>True) domain)
    rules proof witnessVals ⟨admitted,trivial⟩ witnessBounds witness_bounded witnessState witness_typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    pipeline,leftRun,rightRun,Option.map_some] at observed
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((1 : Fin 262144),PUnit.unit)
  simp only [interface,VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.IO.FP.io,
    VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.IO.core,if_pos trivial,
    TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 1))=some (mapCell id (right.mem "out" 1)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact distinct_outputs cells

#axiomsClean witness_executions
#axiomsClean inequivalent
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
