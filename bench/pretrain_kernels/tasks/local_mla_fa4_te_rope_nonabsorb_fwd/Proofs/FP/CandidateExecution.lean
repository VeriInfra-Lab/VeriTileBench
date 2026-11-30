import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateQueryRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateFirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateFirstValue
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model witnessRest scoreWord)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (backend withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData (FirstHeads)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

private abbrev body := SourceLayout.candidate
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code readonly s t ran.ran).trans (data i inside)

private theorem zeroes {s : State Word} {r : RegionName} {n k : Nat} (fit : n ≤ k)
    (data : MemoryAs s r k (fun _ => bf plus16)) :
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory s r n :=
  fun i inside => ⟨Bool.false, data i (inside.trans_le fit)⟩

private theorem join {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (offset span : Nat) (first : Trace M limits (code.take offset) s t)
    (next : Trace M limits ((code.drop offset).take span) t u) :
    Trace M limits (code.take (offset + span)) s u :=
  (List.take_add (l := code) (i := offset) (j := span)).symm ▸ first.concat next

#axiomsClean keep
#axiomsClean zeroes
#axiomsClean join

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s) :
    ∃ t, Trace (backend (withKeyWidth rest)) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  let profile := AngleWords.profile (withKeyWidth (withSincos rest))
  let P := witnessRest profile
  obtain ⟨a, at186, proj⟩ := CandidateProjection.execute (withKeyWidth rest) s input
  obtain ⟨b, query, qzero, angles⟩ := CandidateQueryRotation.execute rest a proj.query
  obtain ⟨c, key, kzero⟩ := CandidateKeyRotation.execute rest b angles (keep query (by decide +kernel) proj.key)
  have afterRotary := query.concat key
  obtain ⟨d, heads, khead, values⟩ := CandidateHeadProducts.execute P c
    (keep afterRotary (by decide +kernel) proj.normalizedKey)
    (keep afterRotary (by decide +kernel) proj.keyHeads)
  have q := keep (afterRotary.concat heads) (by decide +kernel) proj.query
  have qRot := keep (key.concat heads) (by decide +kernel) qzero
  have kRot := keep heads (by decide +kernel) kzero
  obtain ⟨e, joined, qfirst, kfirst⟩ := CandidateConcat.execute P d
    (fun i h => q i (h.trans_le (by decide))) (fun i h => khead i (h.trans_le (by decide)))
    (zeroes (by decide) qRot) (zeroes (by decide) kRot)
  obtain ⟨f, qpack, qpacked⟩ := CandidateHeadPack.Query.execute P e qfirst
  have kfirstF : FirstHeads f "candidate_vcat_3" Bool.false := by
    have readonly : ((body.drop 319).take 5).all (avoids "candidate_vcat_3") = Bool.true := by decide +kernel
    constructor
    · intro g
      exact (preserved (model P) "candidate_vcat_3" _ _ readonly e f qpack.ran).trans (kfirst.first g)
    · intro g j other
      obtain ⟨sign, memory⟩ := kfirst.later g j other
      exact ⟨sign, (preserved (model P) "candidate_vcat_3" _ _ readonly e f qpack.ran).trans memory⟩
  obtain ⟨g, kpack, kpacked⟩ := CandidateHeadPack.Key.execute P f kfirstF
  have qpackedG : CandidateHeadPack.Packed g "candidate_vto_copy_28" Bool.true := by
    have readonly : ((body.drop 324).take 5).all (avoids "candidate_vto_copy_28") = Bool.true := by decide +kernel
    constructor
    · intro i
      exact (preserved (model P) "candidate_vto_copy_28" _ _ readonly f g kpack.ran).trans (qpacked.first i)
    · intro i j other
      obtain ⟨sign, memory⟩ := qpacked.later i j other
      exact ⟨sign, (preserved (model P) "candidate_vto_copy_28" _ _ readonly f g kpack.ran).trans memory⟩
  obtain ⟨h, score, word, _⟩ := CandidateWideScore.execute P g qpackedG kpacked
  obtain ⟨i, probabilities, weights⟩ := CandidateFirstAttention.probabilities profile h word
  have stableValues := joined.concat (qpack.concat (kpack.concat (score.concat probabilities)))
  obtain ⟨j, firstValue, firstRows⟩ := CandidateFirstValue.execute P i weights
    (keep stableValues (by decide +kernel) values)
  have at256 := join (code := body) 186 70 at186 query
  have at301 := join (code := body) 256 45 at256 key
  have at309 := join (code := body) 301 8 at301 heads
  have at319 := join (code := body) 309 10 at309 joined
  have at324 := join (code := body) 319 5 at319 qpack
  have at329 := join (code := body) 324 5 at324 kpack
  have at333 := join (code := body) 329 4 at329 score
  have at371 := join (code := body) 333 38 at333 probabilities
  have at375 := join (code := body) 371 4 at371 firstValue
  have weightFrame := afterRotary.concat (heads.concat (stableValues.concat firstValue))
  obtain ⟨k, middle, seed, weights⟩ := CandidateLaterSegments.execute P j firstRows
    (keep weightFrame (by decide +kernel) proj.outputWeights)
  obtain ⟨t, tail, observed⟩ := CandidateOutput.execute profile k seed weights
  have at431 := join (code := body) 375 56 at375 middle
  exact ⟨t, List.take_append_drop 431 body ▸ at431.concat tail, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateExecution

