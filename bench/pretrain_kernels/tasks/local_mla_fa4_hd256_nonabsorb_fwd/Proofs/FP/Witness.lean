import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateRun
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest nan16)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 17000000

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.original, backend:=projectionModel (witnessRest rest), pids:=fun _=>0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel:=Kernels.candidate, backend:=projectionModel (witnessRest rest), pids:=fun _=>0 }

theorem admitted : IO.FP.admissible inputVals := trivial

theorem sample_inputs (rest : Algebra Word) :
    MemoryAs ((oldJob rest).initial sample) "input0" 131072 (fun i=>bf (tokens i)) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter0" 131072 (fun i=>fp (queryProjection i)) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter1" 256 (fun _=>fp zero32) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter2" 524288 (fun i=>fp (queryHeads i)) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter3" 163840 (fun i=>fp (keyProjection i)) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter4" 256 (fun _=>fp zero32) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter5" 917504 (fun i=>fp (keyHeads i)) ∧
    MemoryAs ((oldJob rest).initial sample) "parameter6" 1048576 (fun _=>fp zero32) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (intro i _; rw [Invocation.initial_mem]; rfl)

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample=some left ∧ runSchedule [newJob rest] sample=some right ∧
      left.mem "out" 0=bf nan16 ∧ right.mem "out" 0=bf plus16 := by
  let s := (oldJob rest).initial sample
  have both : (newJob rest).initial sample=s := rfl
  obtain ⟨input,p0,p1,p2,p3,p4,p5,p6⟩ := sample_inputs rest
  obtain ⟨left,oldTrace,reference⟩ := original_run rest bounds witness_fits s input p0 p1 p2 p3 p4 p5 p6
  obtain ⟨right,newTrace,proposed⟩ := candidate_run rest bounds witness_fits s input p0 p1 p2 p3 p4 p5 p6
  refine ⟨left,right,?_,?_,?_,?_,reference,proposed⟩
  · simpa only [scheduleSafe_singleton,Invocation.Safe,TraceSafe,oldJob] using oldTrace.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (projectionModel (witnessRest rest)) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [both]
    exact newTrace.safe
  · simpa only [runSchedule_singleton,Invocation.run,FP.Structural.exec,oldJob] using oldTrace.ran
  · rw [runSchedule_singleton]
    change run (projectionModel (witnessRest rest)) Kernels.candidate.surfaceBody ((newJob rest).initial sample)=some right
    rw [both]
    exact newTrace.ran

#axiomsClean sample_inputs
#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.FPWitness
