import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateFirstPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk7
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateSecondPass

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp witnessRest headLane headLane32 model signed predicate causalOff keyWord scoreWord
   runCandidate68 runCandidate69 runCandidate70 runCandidate71 runCandidate72 runCandidate73
   safeCandidate68 safeCandidate69 safeCandidate70 safeCandidate71 safeCandidate72 safeCandidate73
   stageWordsCandidate68 stageWordsCandidate69 stageWordsCandidate70)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstPass (keep Probability Mask)
open CandidateFrontSource (former donorBody slice)
open CandidateProbabilityWords (narrowed)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12500000
set_option linter.unusedVariables false

private theorem layout :
    (widthCandidate64 262144).surfaceBody ++ ((widthCandidate65 262144).surfaceBody ++
      (candidate66.surfaceBody ++ ((widthCandidate67 131072).surfaceBody ++
        ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate68 128).surfaceBody ++
          ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate69 128).surfaceBody ++
            ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate70 16384).surfaceBody ++
              ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate71 131072).surfaceBody ++
                ((VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate72 131072).surfaceBody ++
                  (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate73 131072).surfaceBody)))))))) =
    slice donorBody 330 52 := rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 524288 (fun a => VeriTile.Triton.FP.NonAbsorbWideScore.bf
      (headLane Bool.true (decide (a % 256 = 0)))))
    (key : MemoryAs s "candidate_vcat_3" 524288 (fun a => VeriTile.Triton.FP.NonAbsorbWideScore.bf
      (headLane Bool.false (decide (a % 256 = 0))))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) former (slice donorBody 330 52) s t ∧
      Probability t "candidate_vsoftmax_1" ∧ MemoryAs t "candidate_vto_copy_25" 131072 narrowed ∧
      Mask t "candidate_vgt_1" ∧ MemoryAs t "candidate_vto_copy_23" 262144
        (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  let b := former
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  have fit : Fits b := witness_fits
  let s64 := (runCandidate64 stageModel 262144 s).val
  let s65 := (runCandidate65 stageModel 262144 s64).val
  have trace64 : Trace (model primitive) b (widthCandidate64 262144).surfaceBody s s64 :=
    ⟨(runCandidate64 stageModel 262144 s).property,
      safeCandidate64 stageModel 262144 s b (by decide +kernel) (by decide) (by decide +kernel)⟩
  have trace65 : Trace (model primitive) b (widthCandidate65 262144).surfaceBody s64 s65 :=
    ⟨(runCandidate65 stageModel 262144 s64).property,
      safeCandidate65 stageModel 262144 s64 b (by decide +kernel) (by decide) (by decide +kernel)⟩
  have words64 := stageWordsCandidate64 stageModel 262144 s query
  have first := keep trace65 (by decide +kernel) words64
  have words65 := stageWordsCandidate65 stageModel 262144 s64 (keep trace64 (by decide +kernel) key)
  obtain ⟨s66, trace66, _, words66⟩ := runScoreCandidate66 stageModel b s65 first words65
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let pack67 := runCandidate67 stageModel 131072 s66
  let s67 := pack67.val
  have trace67 : Trace (model primitive) b (widthCandidate67 131072).surfaceBody s66 s67 :=
    ⟨pack67.property, safeCandidate67 stageModel 131072 s66 b (fit "candidate_vbmm_4" 131072 (by decide)) (by decide) (by decide +kernel)⟩
  have words67 : MemoryAs s67 "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := stageWordsCandidate67 stageModel 131072 s66 (by decide) words66
  let pack68 := runCandidate68 primitive 128 s67
  let s68 := pack68.val
  have trace68 : Trace (model primitive) b (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate68 128).surfaceBody s67 s68 :=
    ⟨pack68.property, safeCandidate68 primitive 128 s67 b (by decide) (by decide +kernel)⟩
  have words68 : MemoryAs s68 "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)) := stageWordsCandidate68 primitive 128 s67 (by decide)
  let pack69 := runCandidate69 primitive 128 s68
  let s69 := pack69.val
  have trace69 : Trace (model primitive) b (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate69 128).surfaceBody s68 s69 :=
    ⟨pack69.property, safeCandidate69 primitive 128 s68 b (fit "candidate_vadd_7" 128 (by decide)) (by decide) (by decide +kernel)⟩
  have words69 : MemoryAs s69 "candidate_vsub_3" 128 (fun a=>signed (a : Int)) := stageWordsCandidate69 primitive 128 s68 (by decide) words68
  let pack70 := runCandidate70 primitive 16384 s69
  let s70 := pack70.val
  have trace70 : Trace (model primitive) b (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate70 16384).surfaceBody s69 s70 :=
    ⟨pack70.property, safeCandidate70 primitive 16384 s69 b (fit "candidate_vsub_3" 128 (by decide)) (by decide) (by decide +kernel)⟩
  have words70 : MemoryAs s70 "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)) := stageWordsCandidate70 primitive 16384 s69 (by decide) words69
  let pack71 := runCandidate71 primitive 131072 s70
  let s71 := pack71.val
  have trace71 : Trace (model primitive) b (VeriTile.Triton.FP.NonAbsorbWideScore.widthCandidate71 131072).surfaceBody s70 s71 :=
    ⟨pack71.property, safeCandidate71 primitive 131072 s70 b (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_20" 131072 (by decide)) (by decide) (by decide +kernel)⟩
  have words71 : MemoryAs s71 "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalHDWord a)) := stageWordsCandidate71 primitive 131072 s70 (by decide) words70 (keep (trace68.concat (trace69.concat trace70)) (by decide +kernel) words67)
  let cfg := projectionRest rest
  let M := witnessRest cfg
  let s72 := (runCandidate72 M 131072 s71).val
  let t := (runCandidate73 M 131072 s72).val
  have prob : Probability s72 "candidate_vsoftmax_1" :=
    CandidateProbabilityWords.second_words cfg 131072 s71 words71
  have trace72 := (show Trace (model primitive) b _ s71 s72 from
    ⟨(runCandidate72 M 131072 s71).property,
      safeCandidate72 M 131072 s71 b (by decide +kernel) (by decide) (by decide +kernel)⟩)
  have trace73 := (show Trace (model primitive) b _ s72 t from
    ⟨(runCandidate73 M 131072 s72).property,
      safeCandidate73 M 131072 s72 b (by decide +kernel) (by decide) (by decide +kernel)⟩)
  have afterMask := trace71.concat (trace72.concat trace73)
  have after := trace66.concat (trace67.concat (trace68.concat (trace69.concat (trace70.concat afterMask))))
  exact ⟨t, pin (trace64.concat (trace65.concat after)) layout,
    keep trace73 (by decide +kernel) prob,
    CandidateProbabilityWords.second_narrowed M 131072 s72 (by decide) prob,
    keep afterMask (by decide +kernel) words70,
    keep after (by decide +kernel) first⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateSecondPass
