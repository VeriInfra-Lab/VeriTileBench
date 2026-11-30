import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateSecondPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparsePrefixReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.SecondKeyReadback
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf witnessRest headLane headLane32 model)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFrontSource (former donorBody slice)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_absorb_vs_nonabsorb_dx.SparsePrefixReadback (carry)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7300000

theorem readback (rest : Algebra Word) (s t : State Word)
    (key : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0)))))
    (ran : Trace (projectionModel (witnessRest rest)) former (slice donorBody 330 52) s t) :
    MemoryAs t "candidate_vto_copy_24" 262144 (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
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
  have words65 := stageWordsCandidate65 stageModel 262144 s64 (keep trace64 (by decide +kernel) key)
  have prior : Trace (projectionModel (witnessRest rest)) b ((donorBody.drop 330).take 10) s s65 :=
    pin (trace64.concat trace65) (by rfl)
  exact carry (body := donorBody.drop 330) (start := 10) (count := 42)
    prior ran _ (by decide +kernel) words65

#axiomsClean readback
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.SecondKeyReadback
