import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalGradientWitness
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateGradientWitness

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private theorem attach (kernel : ComputeKernel) (M : Algebra Word) (t : State Word)
    (initializes : (⟨kernel, M, [], Bool.false, fun _ => 0, fun _ => Bool.true, none⟩ :
      Invocation Word).initial sample = sample)
    (trace : Trace M bounds kernel.surfaceBody sample t) :
    ScheduleSafe bounds [{ kernel := kernel, backend := M, pids := fun _ => 0 }] sample ∧
    runSchedule [{ kernel := kernel, backend := M, pids := fun _ => 0 }] sample = some t := by
  exact ⟨by simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, initializes] using trace.safe,
    by simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, initializes] using trace.ran⟩

theorem witness_runs (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [{ kernel := Kernels.original, backend := model rest, pids := fun _ => 0 }] sample ∧
      ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := model rest, pids := fun _ => 0 }] sample ∧
      runSchedule [{ kernel := Kernels.original, backend := model rest, pids := fun _ => 0 }] sample = some left ∧
      runSchedule [{ kernel := Kernels.candidate, backend := model rest, pids := fun _ => 0 }] sample = some right ∧
      left.mem "out" 384 = Cell.mk .bf16 (store16 (FP.Value.ofBits .bf16 0x0000)) ∧
      right.mem "out" 384 = Cell.mk .bf16 (store16 (FP.Value.ofBits .bf16 0x3191)) := by
  obtain ⟨startedOld, oldTrace, oldInputs⟩ := original_inputs rest
  obtain ⟨startedNew, newTrace, newInputs⟩ := candidate_inputs rest
  let left := execute (originalGradientSteps rest) startedOld
  let right := execute (candidateGradientSteps rest) startedNew
  have completeOld : Trace (model rest) bounds Kernels.original.surfaceBody sample left := by
    rw [original_exact rest]
    exact oldTrace.concat (traced _ _)
  have completeNew : Trace (model rest) bounds Kernels.candidate.surfaceBody sample right := by
    rw [candidate_exact rest]
    exact newTrace.concat (traced _ _)
  obtain ⟨oldSafe, oldRun⟩ := attach Kernels.original (model rest) left rfl completeOld
  obtain ⟨newSafe, newRun⟩ := attach Kernels.candidate (model rest) right rfl completeNew
  refine ⟨left, right, oldSafe, newSafe, oldRun, newRun, ?_, ?_⟩
  · simpa only [gradient_words.1] using original_gradient rest startedOld oldInputs
  · simpa only [gradient_words.2] using candidate_gradient rest startedNew newInputs

theorem output_words_differ :
    Cell.mk .bf16 (store16 (FP.Value.ofBits .bf16 0x0000)) ≠
      Cell.mk .bf16 (store16 (FP.Value.ofBits .bf16 0x3191)) := by
  intro same
  have readouts := congrArg (fun v : Cell Word => (v.read .bf16).bf) same
  have words : (FP.Value.ofBits .bf16 0x0000) ≠ (FP.Value.ofBits .bf16 0x3191) := by decide +kernel
  exact words (by simpa only [Cell.read_same, store16] using readouts)

#axiomsClean witness_runs
#axiomsClean output_words_differ

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
