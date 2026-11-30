import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalExecution
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.WitnessIO

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_padded
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample output_words_differ)
open VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace FPWitness

private theorem attach (kernel : ComputeKernel) (M : Algebra Word) (t : State Word)
    (initializes : (⟨kernel,M,[],Bool.false,fun _=>0,fun _=>Bool.true,none⟩ : Invocation Word).initial sample=sample)
    (trace : Trace M bounds kernel.surfaceBody sample t) :
    ScheduleSafe bounds [{kernel:=kernel,backend:=M,pids:=fun _=>0}] sample ∧
    runSchedule [{kernel:=kernel,backend:=M,pids:=fun _=>0}] sample=some t := by
  exact ⟨by simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,initializes] using trace.safe,
    by simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,initializes] using trace.ran⟩

theorem runs (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] sample ∧
      ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample ∧
      runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] sample=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (store16 minus16) ∧
      right.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  have capacities : Caps bounds := by
    constructor <;> decide +kernel
  obtain ⟨left,done,outLeft⟩ := execute_original rest bounds capacities
  obtain ⟨right,finished,outRight⟩ := execute_candidate rest bounds capacities
  have l := attach Kernels.original (model rest) left (by rfl) done
  have r := attach Kernels.candidate (model rest) right (by rfl) finished
  exact ⟨left,right,l.1,r.1,l.2,r.2,outLeft,outRight⟩

#axiomsClean runs
end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_fused_permute_padded
