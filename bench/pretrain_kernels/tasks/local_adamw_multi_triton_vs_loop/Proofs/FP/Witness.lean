import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalWhole
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateWhole
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

def originalInvocation (rest : Algebra Word) : Invocation Word where
  kernel := Kernels.original
  backend := model rest
  pids := fun _=>0

def candidateInvocation (rest : Algebra Word) : Invocation Word where
  kernel := Kernels.candidate
  backend := model rest
  pids := fun _=>0

theorem counterexample (rest : Algebra Word) :
    ∃ left right, ScheduleSafe bounds [originalInvocation rest] seed ∧
      ScheduleSafe bounds [candidateInvocation rest] seed ∧
      runSchedule [originalInvocation rest] seed=some left ∧
      runSchedule [candidateInvocation rest] seed=some right ∧
      left.mem "out" 0=Cell.mk .real negZero ∧ right.mem "out" 0=Cell.mk .real posZero := by
  have param : seed.mem "parameter0" 0=Cell.mk .real negZero := by simp [seed]
  have grad : seed.mem "input0" 0=Cell.mk .bf16 posZero := by simp [seed]
  obtain ⟨left,oldRun,oldSafe,oldValue⟩ := original_whole rest ((originalInvocation rest).initial seed)
    (by exact param) (by exact grad)
  obtain ⟨right,newRun,newSafe,newValue⟩ := candidate_whole rest ((candidateInvocation rest).initial seed)
    (by exact param) (by exact grad)
  refine ⟨left,right,?_,?_,?_,?_,oldValue,newValue⟩
  · rw [scheduleSafe_singleton]
    exact oldSafe
  · rw [scheduleSafe_singleton]
    exact newSafe
  · rw [runSchedule_singleton]
    exact oldRun
  · rw [runSchedule_singleton]
    exact newRun

def originalPipeline (rest : Algebra Word) (D : FP.Guarded.Domain Word) :
    ProgramIO.GuardedProgram interface (fun vals=>IO.FP.admissible vals ∧ True) D where
  jobs := [originalInvocation rest]
  outputPrecision := [.fp32]

def candidatePipeline (rest : Algebra Word) (D : FP.Guarded.Domain Word) :
    ProgramIO.GuardedProgram interface (fun vals=>IO.FP.admissible vals ∧ True) D where
  jobs := [candidateInvocation rest]
  outputPrecision := [.fp32]

refutation inequivalent (rest : Algebra Word) (D : FP.Guarded.Domain Word)
    (R : Spec.Assumptions FP.GuardedFragment) :
    originalPipeline rest D ≡[R] candidatePipeline rest D := by
  intro equivalent
  obtain ⟨left,right,_,_,oldRun,newRun,oldValue,newValue⟩ := counterexample rest
  have observed := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (originalPipeline rest D) (candidatePipeline rest D)
    R equivalent sample ⟨trivial,trivial⟩ bounds sample_bounds seed sample_typed
  change (Option.map _ (runSchedule [originalInvocation rest] seed)) =
    (Option.map _ (runSchedule [candidateInvocation rest] seed)) at observed
  rw [oldRun,newRun] at observed
  simp only [Option.map_some] at observed
  have lane := congrFun (congrFun (Option.some.inj observed) (0 : Fin 1)) ((0 : Fin 16384),PUnit.unit)
  simp only [interface,IO.FP.io,IO.core,if_pos trivial] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  rw [oldValue,newValue] at lane
  have same := congrArg (Cell.read .real) (Option.some.inj lane)
  simp only [mapCell,mapValue,id_eq,Cell.read_same] at same
  exact witness_words.2.2.2.2 same

#axiomsClean counterexample
#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
