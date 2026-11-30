import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.CandidateFailure
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_rope_interleave_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeInterleaveDXPair (Caps execute_original candidate_fails model)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace FPWitness

/-- This is a failure of the checked-in register lookup, independent of the floating algebra. -/
theorem candidate_fails_at (M : Algebra Word) :
    runSchedule [{kernel:=Kernels.candidate,backend:=M,pids:=fun _=>0}] sample=none := by
  simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec]
  exact candidate_fails _ _

theorem original_runs (rest : Algebra Word) :
    ∃ final, ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] sample ∧
      runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] sample=some final := by
  have cap : Caps bounds := by constructor <;> decide +kernel
  obtain ⟨final,trace⟩ := execute_original rest bounds cap sample
  have initial : (⟨Kernels.original,model rest,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ :
    Invocation Word).initial sample=sample := by rfl
  exact ⟨final,by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,initial] using trace.safe,
    by simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,initial] using trace.ran⟩

#axiomsClean candidate_fails_at
#axiomsClean original_runs
end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_rope_interleave_dx
