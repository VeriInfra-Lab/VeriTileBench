import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.AttentionForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateExecution
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CompleteCandidate
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend (geometricInput)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden (Segment)
open CandidateForwardSource (names)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000

private theorem wide {t : State Word} (seg : Segment) (side : Bool)
    (data : local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden.Widened t seg side) :
    CandidateProbabilities.Wide (relabel names t) seg side := by
  intro i live
  have sourceSize : i < local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden.size seg := by cases seg <;> exact live
  obtain ⟨v, cell, fact⟩ := data i sourceSize
  have port : names.regions (local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden.dest seg side) =
      (if side then CandidateProbabilities.qPort seg else CandidateProbabilities.kPort seg) := by
    cases seg <;> cases side <;> decide +kernel
  have atPort := relabel_mem names t (local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden.dest seg side) i
  rw [port] at atPort
  exact ⟨v, atPort.trans cell, fact⟩

private theorem mapped {t : State Word} (seg : Segment) (data : local_mla_fa4_hd256_nonabsorb_varlen_dx.SegmentProbabilities.Data seg t) :
    CandidateProbabilities.Data seg (relabel names t) := by
  have p : names.regions (local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Softmax.target seg) = CandidateProbabilities.pPort seg := by cases seg <;> decide +kernel
  have w : names.regions (local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Narrow.target seg) = CandidateProbabilities.wPort seg := by cases seg <;> decide +kernel
  refine ⟨?_, ?_, wide seg _ data.query, wide seg _ data.key⟩
  · have obs := target_memory (names := names) p data.probability
    cases seg <;> exact obs
  · have obs := target_memory (names := names) w data.weights
    cases seg <;> exact obs

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine (withBf16Add rest)) WitnessInput.bounds Kernels.candidate.surfaceBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 0 = bf plus16 := by
  let s := job.initial WitnessInput.sample
  let cfg := geometricInput rest
  have upstream := WitnessInput.upstream job
  obtain ⟨a, forward, data⟩ := AttentionForward.execute (withBf16Add rest) s (WitnessInput.parameters job)
  have outWeights : MemoryAs (relabel names a) "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) :=
    target_memory (names := names) (by decide +kernel) data.output
  obtain ⟨c, gradient, g⟩ := CandidateUpstream.execute (withBf16Add cfg) (relabel names a)
    (keep forward (by decide +kernel) upstream) outWeights
  have value : CandidateActivation.values (relabel names a) := target_memory (names := names) (by decide +kernel) data.values
  have coef : CandidateActivation.coefficients (relabel names a) := target_memory (names := names) (by decide +kernel) data.normalized
  have phases (seg : Segment) (present : local_mla_fa4_hd256_nonabsorb_varlen_dx.SegmentProbabilities.Data seg a) : CandidateProbabilities.Data seg c :=
    CandidateActivation.keep_phase gradient (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel) (mapped seg present)
  have active : CandidateActivation.Active c := ⟨phases .first data.first, phases .middle data.middle, phases .last data.last,
    keep gradient (by decide +kernel) value, g, keep gradient (by decide +kernel) coef⟩
  obtain ⟨t, tail, word⟩ := CandidateExecution.after_active cfg c active
  exact ⟨t, pin (forward.concat (gradient.concat tail)) (by rfl), word⟩
#axiomsClean mapped
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CompleteCandidate
