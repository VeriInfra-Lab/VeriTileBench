import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateFirstProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputStore


namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private abbrev bounds := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.candidateBody

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i h => (preserved M r i code readonly s t ran.ran).trans (data i h)

private theorem keep_heads {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {side : Bool} (ran : Trace M bounds code s t)
    (readonly : code.all (avoids r) = Bool.true) (data : CandidateHeadData.FirstHeads s r side) :
    CandidateHeadData.FirstHeads t r side where
  first g := (preserved M r _ code readonly s t ran.ran).trans (data.first g)
  later g i off := by
    obtain ⟨sign, word⟩ := data.later g i off
    exact ⟨sign, (preserved M r _ code readonly s t ran.ran).trans word⟩

private theorem keep_packed {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {side : Bool} (ran : Trace M bounds code s t)
    (readonly : code.all (avoids r) = Bool.true) (data : CandidateHeadPack.Packed s r side) :
    CandidateHeadPack.Packed t r side where
  first g := (preserved M r _ code readonly s t ran.ran).trans (data.first g)
  later g i off := by
    obtain ⟨sign, word⟩ := data.later g i off
    exact ⟨sign, (preserved M r _ code readonly s t ran.ran).trans word⟩

private theorem layout :
    ((body Bool.false).drop 329).take 5 ++
      (((body Bool.false).drop 334).take 5 ++
        (((body Bool.false).drop 339).take 4 ++
          (((body Bool.false).drop 343).take 38 ++
            (((body Bool.false).drop 381).take 4 ++
              (((body Bool.false).drop 385).take 112 ++
                (((body Bool.false).drop 497).take 5 ++
                  (((body Bool.false).drop 502).take 8 ++ ((body Bool.false).drop 510).take 4))))))) =
    (body Bool.false).drop 329 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.candidateBody
  CandidateOutputJoin.evaluate CandidateOutputStore.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : CandidateHeadData.FirstHeads s "candidate_vcat_7" Bool.true)
    (key : CandidateHeadData.FirstHeads s "candidate_vcat_8" Bool.false)
    (values : MemoryAs s "candidate_vbmm_3" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds ((body Bool.false).drop 329) s t ∧
      t.mem "out" 0 = bf plus16 := by
  let M := TrigonometricProfile.primitive rest
  let base := AngleWords.profile (TrigonometricProfile.withSincos rest)
  obtain ⟨h, rh, packedQ⟩ := CandidateHeadPack.Query.execute M Bool.false s query
  obtain ⟨i, ri, packedK⟩ := CandidateHeadPack.Key.execute M Bool.false h
    (keep_heads rh (by decide +kernel) key)
  obtain ⟨j, rj, firstScore, _⟩ := CandidateWideScore.execute M Bool.false i
    (keep_packed ri (by decide +kernel) packedQ) packedK
  obtain ⟨k, rk, probability⟩ := CandidateFirstProbabilities.execute base Bool.false j firstScore
  have readValue := rh.concat (ri.concat (rj.concat rk))
  have firstValues := keep readValue (by decide +kernel) values
  obtain ⟨l, rl, firstValues⟩ := FirstValues.execute M Bool.false k probability firstValues
  obtain ⟨u, ru, ready⟩ := CandidateLaterSegments.execute M Bool.false l firstValues
  let joining := CandidateOutputJoin.evaluate M 131072 u
  let v := joining.val
  have rv := pin
    (show Trace (model M) bounds (CandidateOutputJoin.code 131072).surfaceBody u v from
      ⟨joining.property, CandidateOutputJoin.safe M 131072 u bounds (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputJoin.source Bool.false)
  have joined := CandidateOutputJoin.words M 131072 u (by decide) ready
  have throughJoin := readValue.concat (rl.concat (ru.concat rv))
  obtain ⟨w, projection, _, zero⟩ := CandidateOutputProjection.execute M Bool.false bounds v joined (keep throughJoin (by decide +kernel) weight)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let result := CandidateOutputStore.evaluate M 65536 w
  have last := pin
    (show Trace (model M) bounds (CandidateOutputStore.code 65536).surfaceBody w result.val from
      ⟨result.property, CandidateOutputStore.safe M 65536 w bounds
        (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputStore.source Bool.false)
  have checked := rh.concat (ri.concat (rj.concat (rk.concat (rl.concat (ru.concat
    (rv.concat (projection.concat last)))))))
  exact ⟨result.val, pin checked layout, CandidateOutputStore.words M 65536 w zero (by decide)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateSuffix
