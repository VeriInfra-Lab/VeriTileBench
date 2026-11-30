import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalRun
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateRun
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.FA4MLA (model largest16)
open VeriTile.Triton.FP.FA4MLA.Prefill
noncomputable section
set_option maxRecDepth 12500
set_option maxHeartbeats 10000000

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.original, backend:=model rest, pids:=fun _=>0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.candidate, backend:=model rest, pids:=fun _=>0 }

theorem sample_selected (rest : Algebra Word) : SelectedInputs ((oldJob rest).initial sample) := by
  constructor
  · intro i
    rw [Invocation.initial_mem]
    simp only [sample,inputValue,bf16Cell,finiteWord,show ("input0":RegionName) ≠ "input1" by decide,
      true_and,false_and,or_false]
  · intro i
    rw [Invocation.initial_mem]
    simp only [sample,inputValue,bf16Cell,finiteWord,show ("input1":RegionName) ≠ "input0" by decide,
      true_and,false_and,false_or]
  · intro i
    rw [Invocation.initial_mem]
    simp only [sample,inputValue,bf16Cell,show ("input2":RegionName) ≠ "input0" by decide,
      show ("input2":RegionName) ≠ "input1" by decide,false_and,or_self,if_false]
  · intro i
    rw [Invocation.initial_mem]
    simp only [sample,inputValue,bf16Cell,show ("input3":RegionName) ≠ "input0" by decide,
      show ("input3":RegionName) ≠ "input1" by decide,false_and,or_self,if_false]

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample=some left ∧ runSchedule [newJob rest] sample=some right ∧
      left.mem "out" 0=bf16Cell nan16 ∧ right.mem "out" 0=bf16Cell plus16 := by
  let s := (oldJob rest).initial sample
  have both : (newJob rest).initial sample=s := rfl
  obtain ⟨left,oldTrace,reference⟩ := original_run rest bounds witness_fits s (sample_selected rest)
  obtain ⟨right,newTrace,candidate⟩ := candidate_run rest bounds witness_fits s (sample_selected rest)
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

#axiomsClean sample_selected
#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.FPWitness
