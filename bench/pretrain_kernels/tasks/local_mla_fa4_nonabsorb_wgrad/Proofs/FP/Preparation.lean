import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MaskReuse

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.Preparation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs Projected)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary
  (backend limits keep originalBody candidateBody)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 7600000

private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

abbrev referenceCode := originalBody.take 70 ++
  (slice originalBody 75 5 ++ (slice originalBody 90 9 ++ slice originalBody 70 5))

abbrev candidateCode := candidateBody.take 70 ++
  (slice candidateBody 75 5 ++ slice candidateBody 70 5)

private theorem ref_output : (widthOriginal15 524288).surfaceBody = slice originalBody 75 5 := rfl
private theorem ref_key : (widthOriginal14 524288).surfaceBody = slice originalBody 70 5 := rfl
private theorem cand_output : (widthCandidate15 524288).surfaceBody = slice candidateBody 75 5 := rfl
private theorem cand_key : (widthCandidate14 524288).surfaceBody = slice candidateBody 70 5 := rfl

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits referenceCode s t ∧ Projected "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let cfg := witnessRest (projectionRest (literalRest rest))
  let M := backend rest
  obtain ⟨a, front, ready⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.original rest s input
  let output := runOriginal15 cfg 524288 a
  have outRun : Trace M limits (slice originalBody 75 5) a output.val :=
    pin ⟨output.property, safeOriginal15 cfg 524288 a limits (by decide +kernel) (by decide) (by decide +kernel)⟩
      ref_output
  have outWord := stageWordsOriginal15 cfg 524288 a (by decide) ready.scaledOutput
  obtain ⟨b, maskRun, maskWord, _⟩ :=
    local_mla_fa4_nonabsorb_sink_fwd.MaskReuse.execute_mask cfg limits output.val
      (by decide +kernel) (by decide +kernel)
  let key := runOriginal14 cfg 524288 b
  have keyRun : Trace M limits (slice originalBody 70 5) b key.val :=
    pin ⟨key.property, safeOriginal14 cfg 524288 b limits (by decide +kernel) (by decide) (by decide +kernel)⟩
      ref_key
  have sinceSplit := outRun.concat (maskRun.concat keyRun)
  have keyData := stageWordsOriginal14 cfg 524288 b (by decide)
    (keep (outRun.concat maskRun) (by decide +kernel) ready.scaledKey)
  exact ⟨key.val, front.concat sinceSplit,
    ⟨keep sinceSplit (by decide +kernel) ready.tokens,
     keep sinceSplit (by decide +kernel) ready.queryWeight,
     keep sinceSplit (by decide +kernel) ready.queryNorm,
     keep sinceSplit (by decide +kernel) ready.queryHeads,
     keep sinceSplit (by decide +kernel) ready.keyWeight,
     keep sinceSplit (by decide +kernel) ready.keyNorm, keyData,
     keep (maskRun.concat keyRun) (by decide +kernel) outWord⟩,
    keep keyRun (by decide +kernel) maskWord⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits candidateCode s t ∧ Projected "candidate_" t := by
  let cfg := witnessRest (projectionRest (literalRest rest))
  let M := backend rest
  obtain ⟨a, front, ready⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.candidate rest s input
  let output := runCandidate15 cfg 524288 a
  have outRun : Trace M limits (slice candidateBody 75 5) a output.val :=
    pin ⟨output.property, safeCandidate15 cfg 524288 a limits (by decide +kernel) (by decide) (by decide +kernel)⟩
      cand_output
  have outWord := stageWordsCandidate15 cfg 524288 a (by decide) ready.scaledOutput
  let key := runCandidate14 cfg 524288 output.val
  have keyRun : Trace M limits (slice candidateBody 70 5) output.val key.val :=
    pin ⟨key.property, safeCandidate14 cfg 524288 output.val limits (by decide +kernel) (by decide) (by decide +kernel)⟩
      cand_key
  have sinceSplit := outRun.concat keyRun
  have keyData := stageWordsCandidate14 cfg 524288 output.val (by decide)
    (keep outRun (by decide +kernel) ready.scaledKey)
  exact ⟨key.val, front.concat sinceSplit,
    ⟨keep sinceSplit (by decide +kernel) ready.tokens,
     keep sinceSplit (by decide +kernel) ready.queryWeight,
     keep sinceSplit (by decide +kernel) ready.queryNorm,
     keep sinceSplit (by decide +kernel) ready.queryHeads,
     keep sinceSplit (by decide +kernel) ready.keyWeight,
     keep sinceSplit (by decide +kernel) ready.keyNorm, keyData,
     keep keyRun (by decide +kernel) outWord⟩⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.Preparation
