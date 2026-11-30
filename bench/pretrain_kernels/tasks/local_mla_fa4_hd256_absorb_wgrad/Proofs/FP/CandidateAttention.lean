import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (slice targetBody limits)
open CandidateProjections (keep)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 7900000

private abbrev Values (s : State Word) :=
  MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)

private theorem frame {code : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (present : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r present

private theorem first_layout :
    slice targetBody 272 46 ++ (slice targetBody 318 11 ++ (slice targetBody 329 5 ++
      (slice targetBody 334 4 ++ slice targetBody 338 11))) = slice targetBody 272 77 := rfl

private theorem second_layout :
    slice targetBody 349 36 ++ (slice targetBody 385 11 ++ (slice targetBody 396 5 ++
      (slice targetBody 401 4 ++ slice targetBody 405 11))) = slice targetBody 349 67 := rfl

private theorem layout :
    slice targetBody 272 77 ++ (slice targetBody 349 67 ++ slice targetBody 416 10) =
      slice targetBody 272 154 := rfl

private structure First (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  values : MemoryAs s "candidate_vbmm_7" 262144 (fun _ => bf plus16)
  logsumexp : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell

private structure Second (s : State Word) : Prop where
  values : MemoryAs s "candidate_vbmm_9" 262144 (fun _ => bf plus16)
  logsumexp : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell

private theorem first_head_frames :
    (["candidate_vcat_3", "candidate_vcat_4"] : List RegionName).all
      (fun r => (slice targetBody 318 11 ++ (slice targetBody 329 5 ++
        (slice targetBody 334 4 ++ slice targetBody 338 11))).all (avoids r)) = Bool.true := by
  decide +kernel

attribute [local irreducible] local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
private theorem first (rest : Algebra Word) (s : State Word) (rotated : CandidateRotary.Ready s)
    (keys : CandidateProjections.Key s) (v : Values s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 272 77) s t ∧ First t := by
  obtain ⟨a, scores, q, k, logits⟩ := CandidateScores.first rest s rotated keys
  obtain ⟨b, norm, probs⟩ := CandidateNormalization.execute rest a .first logits
  obtain ⟨c, narrow, weights⟩ := CandidateValueCast.execute rest b .first probs
  have beforeDot := scores.concat (norm.concat narrow)
  obtain ⟨d, dot, result⟩ := CandidateValueDot.First.execute rest c weights
    (keep beforeDot (by decide +kernel) v)
  have throughDot := norm.concat (narrow.concat dot)
  obtain ⟨t, lse, sums⟩ := CandidateLogNormalizer.execute rest .first d
    (keep throughDot (by decide +kernel) logits)
  have afterScores := norm.concat (narrow.concat (dot.concat lse))
  exact ⟨t, pin (scores.concat afterScores) first_layout,
    ⟨keep afterScores (frame first_head_frames (by decide)) q,
      keep afterScores (frame first_head_frames (by decide)) k,
      keep lse (by decide +kernel) result, sums⟩⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
private theorem second (rest : Algebra Word) (s : State Word) (prepared : First s) (v : Values s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 349 67) s t ∧ Second t := by
  obtain ⟨a, scores, logits⟩ := CandidateScores.second rest s prepared.query prepared.key
  obtain ⟨b, norm, probs⟩ := CandidateNormalization.execute rest a .second logits
  obtain ⟨c, narrow, weights⟩ := CandidateValueCast.execute rest b .second probs
  have beforeDot := scores.concat (norm.concat narrow)
  obtain ⟨d, dot, result⟩ := CandidateValueDot.Second.execute rest c weights
    (keep beforeDot (by decide +kernel) v)
  have throughDot := norm.concat (narrow.concat dot)
  obtain ⟨t, lse, sums⟩ := CandidateLogNormalizer.execute rest .second d
    (keep throughDot (by decide +kernel) logits)
  exact ⟨t, pin (scores.concat (norm.concat (narrow.concat (dot.concat lse)))) second_layout,
    ⟨keep lse (by decide +kernel) result, sums⟩⟩

structure Ready (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  values : CandidateJoin.Values s
  normalizers : CandidateJoin.Normalizers s

private theorem after_first_frames :
    (["candidate_vcat_3", "candidate_vcat_4"] : List RegionName).all
      (fun r => (slice targetBody 349 67 ++ slice targetBody 416 10).all (avoids r)) = Bool.true := by
  decide +kernel

attribute [local irreducible] local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (rotated : CandidateRotary.Ready s)
    (keys : CandidateProjections.Key s) (v : Values s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 272 154) s t ∧ Ready t := by
  obtain ⟨a, runFirst, aWords⟩ := first rest s rotated keys v
  obtain ⟨b, runSecond, bWords⟩ := second rest a aWords (keep runFirst (by decide +kernel) v)
  obtain ⟨t, joined, finalValues, finalNormalizers⟩ := CandidateJoin.execute rest b
    (keep runSecond (by decide +kernel) aWords.values) bWords.values
    (keep runSecond (by decide +kernel) aWords.logsumexp) bWords.logsumexp
  have afterFirst := runSecond.concat joined
  exact ⟨t, pin (runFirst.concat afterFirst) layout,
    ⟨keep afterFirst (frame after_first_frames (by decide)) aWords.query,
      keep afterFirst (frame after_first_frames (by decide)) aWords.key,
      finalValues, finalNormalizers⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateAttention
