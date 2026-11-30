import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.AttentionSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateUpstreamSource.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateUpstream
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateSchedule
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend (geometricInput)
open CandidateForwardSource (names)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000

abbrev sharedBackend (rest : Algebra Word) := machine (geometricInput rest)
abbrev tailConfig := CandidateTail.segmentConfiguration

private theorem agree (rest : Algebra Word) : ReferenceProbabilities.machine (tailConfig rest) = sharedBackend rest := by
  apply congrArg local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend
  cases rest
  unfold geometricInput tailConfig CandidateTail.segmentConfiguration profile
    VeriTile.Triton.FP.HD256NonAbsorbScore.projectionRest
    local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
    withLog withBf16Add withBf16Negate withLiterals withKeyWidth withBf16Sums
  congr 1
  funext prec dtype x
  by_cases h : x = 0.02209708691207961
  · subst x
    norm_num
  · by_cases hh : x = 0.5
    · subst x
      norm_num
    · simp [h, hh]

theorem reference (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (sharedBackend rest) WitnessInput.bounds Kernels.original.surfaceBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  rw [← agree]
  exact ReferenceExecution.execute (tailConfig rest) job (by intro p _ ax keep vals; rfl)

private theorem widened {t : State Word} (seg : Segment) (side : Bool) (source : CandidateScoreWiden.Widened t seg side) :
    CandidateReverseCommon.Wide (relabel names t) (if side then CandidateReverseCommon.query seg else CandidateReverseCommon.key seg)
      (8 * local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden.width seg * 256) side := by
  intro i hi
  have within : i < CandidateScoreWiden.size seg := by cases seg <;> exact hi
  obtain ⟨v, cell, fact⟩ := source i within
  have port : names.regions (CandidateScoreWiden.dest seg side) =
      (if side then CandidateReverseCommon.query seg else CandidateReverseCommon.key seg) := by cases seg <;> cases side <;> decide +kernel
  have read := relabel_mem names t (CandidateScoreWiden.dest seg side) i
  rw [port] at read
  exact ⟨v, read.trans cell, fact⟩

private theorem mapped {t : State Word} (seg : Segment) (data : SegmentProbabilities.Data seg t) :
    CandidateReverseCommon.Data seg (relabel names t) := by
  have p : names.regions (ScoreNormalization.Softmax.target seg) = local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProbabilities.pPort seg := by cases seg <;> decide +kernel
  have w : names.regions (ScoreNormalization.Narrow.target seg) = CandidateReverseCommon.weights seg := by cases seg <;> decide +kernel
  refine ⟨?_, ?_, widened seg _ data.query, widened seg _ data.key⟩
  · have obs := target_memory (names := names) p data.probability
    cases seg <;> exact obs
  · have obs := target_memory (names := names) w data.weights
    cases seg <;> exact obs

private theorem saved {t : State Word} (data : CandidateSaved.Data t) : CandidateSaved.Data (relabel names t) where
  qInput := target_memory (names := names) (by decide +kernel) data.qInput
  qNorm := target_memory (names := names) (by decide +kernel) data.qNorm
  kInput := target_memory (names := names) (by decide +kernel) data.kInput
  kNorm := target_memory (names := names) (by decide +kernel) data.kNorm
  qGain := target_memory (names := names) (by decide +kernel) data.qGain
  kGain := target_memory (names := names) (by decide +kernel) data.kGain
  qWeight := target_memory (names := names) (by decide +kernel) data.qWeight
  qHeads := target_memory (names := names) (by decide +kernel) data.qHeads
  kWeight := target_memory (names := names) (by decide +kernel) data.kWeight

private theorem finite {r p : RegionName} {t : State Word} (port : names.regions r = p) (before : FiniteMemory t r 8192) :
    FiniteMemory (relabel names t) p 8192 := by
  intro i hi
  obtain ⟨w, cell, fact⟩ := before i hi
  have observed := relabel_mem names t r i
  rw [port] at observed
  exact ⟨w, observed.trans cell, fact⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (sharedBackend rest) WitnessInput.bounds Kernels.candidate.surfaceBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 0 = bf plus16 := by
  let g := geometricInput rest
  let cfg := tailConfig g
  let s := job.initial WitnessInput.sample
  obtain ⟨v, forward, active, extra⟩ := AttentionSaved.execute (tailConfig rest) s (WitnessInput.parameters job)
  rw [agree rest] at forward
  let a := relabel names v
  let n := CandidateUpstreamSource.names
  have weight : MemoryAs a "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) :=
    target_memory (names := names) (by decide +kernel) active.output
  obtain ⟨x, upstream, up⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateUpstream.execute (withBf16Add cfg) (relabel n.symm a)
    (source_memory (names := n) (by decide +kernel) (keep forward (by decide +kernel) (WitnessInput.upstream job)))
    (source_memory (names := n) (by decide +kernel) weight)
  rw [show local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend (withBf16Add cfg) = sharedBackend rest from CandidateTail.same_machine g] at upstream
  let b := relabel n x
  have projected := CandidateUpstreamSource.Block.transport (sharedBackend rest) a x upstream
  have phase (seg : Segment) (data : SegmentProbabilities.Data seg v) : CandidateReverseCommon.Data seg b :=
    CandidateReverseCommon.keep_phase projected (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel) (mapped seg data)
  have value : CandidateReverseCommon.Values a := target_memory (names := names) (by decide +kernel) active.values
  have inputs : CandidateReverseCommon.Inputs b := ⟨phase .first active.first, phase .middle active.middle, phase .last active.last,
    target_memory (names := n) (by decide +kernel) up, keep projected (by decide +kernel) value⟩
  obtain ⟨c, adjoints, grads⟩ := CandidateAdjoints.execute cfg b inputs
  rw [CandidateTail.same_machine g] at adjoints
  have reverse := projected.concat adjoints
  have heads : AdjointMatrix.HeadKeys.Coefficients a := target_memory (names := names) (by decide +kernel) extra.prepared.keyHeads
  obtain ⟨t, tail, word⟩ := CandidateTail.execute g c grads
    (CandidateSaved.carry reverse (by decide +kernel) (saved extra.rms))
    (keep reverse (by decide +kernel) heads)
    (finite_keep reverse (by decide +kernel) (finite (by decide +kernel) extra.cosine))
    (finite_keep reverse (by decide +kernel) (finite (by decide +kernel) extra.sine))
  exact ⟨t, pin (forward.concat (reverse.concat tail)) (by rfl), word⟩
#axiomsClean reference
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateSchedule
