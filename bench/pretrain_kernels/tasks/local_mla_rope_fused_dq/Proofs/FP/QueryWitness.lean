import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryWitnessIO
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryExecution
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.MLARotary.Prefix (selected)
open VeriTile.Triton.FP.MLARotary.QueryGradient (query_results)
open VeriTile.Triton.FP.RopeLayout (model)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.original, backend:=model (selected rest), pids:=fun _=>0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.candidate, backend:=model (selected rest), pids:=fun _=>0 }

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample=some left ∧ runSchedule [newJob rest] sample=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (store16 minus16) ∧
      right.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let s := (oldJob rest).initial sample
  have both : (newJob rest).initial sample=s := rfl
  have negative : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16) := by
    dsimp only [s]
    rw [Invocation.initial_mem]
    exact first_input
  obtain ⟨left,right,oldTrace,newTrace,oldBits,newBits⟩ := query_results rest bounds caps s negative
  refine ⟨left,right,?_,?_,?_,?_,oldBits,newBits⟩
  · simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,oldJob] using oldTrace.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (model (selected rest)) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [both]
    exact newTrace.safe
  · simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,oldJob] using oldTrace.ran
  · rw [runSchedule_singleton]
    change run (model (selected rest)) Kernels.candidate.surfaceBody ((newJob rest).initial sample)=some right
    rw [both]
    exact newTrace.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FPWitness
