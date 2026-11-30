import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.ReferenceFailure
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (model)
open VeriTile.Triton.FP.FusedDMergingPair (Caps execute_candidate original_fails)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace FPWitness

/-- This is a failure of the checked-in register lookup, independent of the floating algebra. -/
theorem reference_fails (M : Algebra Word) :
    runSchedule [{kernel:=Kernels.original,backend:=M,pids:=fun _=>0}] sample=none := by
  simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec]
  exact original_fails _ _

theorem candidate_runs (rest : Algebra Word) :
    ∃ final, ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample=some final := by
  have cap : Caps bounds := by constructor <;> decide +kernel
  obtain ⟨final,trace⟩ := execute_candidate rest bounds cap sample
  have initial : (⟨Kernels.candidate,model rest,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ :
    Invocation Word).initial sample=sample := by rfl
  exact ⟨final,by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,initial] using trace.safe,
    by simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,initial] using trace.ran⟩

#axiomsClean reference_fails
#axiomsClean candidate_runs
end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
