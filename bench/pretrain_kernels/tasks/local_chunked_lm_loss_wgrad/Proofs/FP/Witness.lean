import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OriginalRun
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.CandidateRun
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.ChunkedLM (model Entire bf f32 signed)
open VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
noncomputable section
set_option maxRecDepth 12500
set_option maxHeartbeats 10000000

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.original, backend:=model rest, pids:=fun _=>0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.candidate, backend:=model rest, pids:=fun _=>0 }

theorem sample_inputs (rest : Algebra Word) :
    (∀ i, ((oldJob rest).initial sample).mem "input0" i = bf (inputWord i)) ∧
    Entire ((oldJob rest).initial sample) "parameter0" (bf plus16) ∧
    Entire ((oldJob rest).initial sample) "parameter1" (signed 0) ∧
    Entire ((oldJob rest).initial sample) "parameter2" (f32 one32) ∧
    Entire ((oldJob rest).initial sample) "vmul" (bf plus16) ∧
    Entire ((oldJob rest).initial sample) "candidate_vmul" (bf plus16) ∧
    Entire ((oldJob rest).initial sample) "input1" (bf upstream16) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (intro i; rw [Invocation.initial_mem]; rfl)

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample=some left ∧ runSchedule [newJob rest] sample=some right ∧
      left.mem "out" 64=bf plus16 ∧ right.mem "out" 64=bf unit16 := by
  let s := (oldJob rest).initial sample
  have both : (newJob rest).initial sample=s := rfl
  obtain ⟨input,weights,labels,selected,v0,v1,upstream⟩ := sample_inputs rest
  obtain ⟨left,oldTrace,reference⟩ := original_run rest bounds witness_fits s input weights v0 labels selected upstream
  obtain ⟨right,newTrace,candidate⟩ := candidate_run rest bounds witness_fits s input weights v1 labels selected upstream
  refine ⟨left,right,?_,?_,?_,?_,reference,candidate⟩
  · simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,oldJob] using oldTrace.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (model rest) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [both]
    exact newTrace.safe
  · simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,oldJob] using oldTrace.ran
  · rw [runSchedule_singleton]
    change run (model rest) Kernels.candidate.surfaceBody ((newJob rest).initial sample)=some right
    rw [both]
    exact newTrace.ran

#axiomsClean sample_inputs
#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FPWitness
