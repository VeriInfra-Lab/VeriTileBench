import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QueryRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateRotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateFirstProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ProjectionRun (Inputs)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private abbrev bounds := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i h => (preserved M r i code readonly s t ran.ran).trans (data i h)

private theorem keep_zero {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace M bounds code s t)
    (readonly : code.all (avoids r) = Bool.true) (data : ZeroMemory s r n) : ZeroMemory t r n := by
  intro i h
  obtain ⟨sign, word⟩ := data i h
  exact ⟨sign, (preserved M r i code readonly s t ran.ran).trans word⟩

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

private theorem extend {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (offset span : Nat) (before : Trace M bounds (code.take offset) s t)
    (after : Trace M bounds ((code.drop offset).take span) t u) :
    Trace M bounds (code.take (offset + span)) s u :=
  pin (before.concat after) (List.take_add (l := code) (i := offset) (j := span)).symm

attribute [local irreducible] SourceLayout.candidateBody
  CandidateOutputJoin.evaluate CandidateOutputStore.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds (body shifted) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := TrigonometricProfile.primitive rest
  let base := AngleWords.profile (TrigonometricProfile.withSincos rest)
  obtain ⟨a, ra, prepared⟩ := ProjectionRun.candidate base shifted s input
  obtain ⟨b, rb, query⟩ := QueryRun.candidate M shifted a prepared
  obtain ⟨c, rc, latent, keys⟩ := KeyRun.candidate M shifted b
    (keep rb (by cases shifted <;> decide +kernel) prepared.input)
    (keep rb (by cases shifted <;> decide +kernel) prepared.keyProjection)
    (keep rb (by cases shifted <;> decide +kernel) prepared.keyGain)
  have queryC := keep rc (by cases shifted <;> decide +kernel) query
  obtain ⟨d, rd, qZero, kZero⟩ := CandidateRotaryPrefix.execute rest shifted c
    (fun i h => queryC i (by omega)) (fun i h => latent i (by omega))
  have normalized := keep rd (by cases shifted <;> decide +kernel) keys
  have headWeights := keep (rb.concat (rc.concat rd)) (by cases shifted <;> decide +kernel) prepared.keyHeads
  obtain ⟨e, re, kHeads⟩ := CandidateHeadProducts.Keys.execute M shifted d normalized headWeights
  obtain ⟨f, rf, vHead⟩ := CandidateHeadProducts.Values.execute M shifted e
    (keep re (by cases shifted <;> decide +kernel) normalized)
    (keep re (by cases shifted <;> decide +kernel) headWeights)
  have beforeConcat := re.concat rf
  have qry := keep (rd.concat beforeConcat) (by cases shifted <;> decide +kernel) queryC
  have kKeep := keep rf (by cases shifted <;> decide +kernel) kHeads
  have kFirst : MemoryAs f "candidate_vbmm_2" 1024
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i h
    have word : f.mem "candidate_vbmm_2" i =
        bf (headLane Bool.false (decide ((i % 1024) % 128 = 0))) :=
      kKeep i (by omega)
    simpa only [Nat.mod_eq_of_lt h] using word
  obtain ⟨g, rg, qr, kr⟩ := CandidateConcat.execute M shifted f (fun i h => qry i (by omega)) kFirst
    (keep_zero beforeConcat (by cases shifted <;> decide +kernel) qZero)
    (keep_zero beforeConcat (by cases shifted <;> decide +kernel) kZero)
  obtain ⟨h, rh, packedQ⟩ := CandidateHeadPack.Query.execute M shifted g qr
  obtain ⟨i, ri, packedK⟩ := CandidateHeadPack.Key.execute M shifted h
    (keep_heads rh (by cases shifted <;> decide +kernel) kr)
  obtain ⟨j, rj, firstScore, _⟩ := CandidateWideScore.execute M shifted i
    (keep_packed ri (by cases shifted <;> decide +kernel) packedQ) packedK
  obtain ⟨k, rk, probability⟩ := CandidateFirstProbabilities.execute base shifted j firstScore
  have readValue := rg.concat (rh.concat (ri.concat (rj.concat rk)))
  have values : MemoryAs k "candidate_vbmm_3" 131072 (fun _ => bf plus16) :=
    keep readValue (by cases shifted <;> decide +kernel) vHead
  obtain ⟨l, rl, firstValues⟩ := FirstValues.execute M shifted k probability values
  obtain ⟨u, ru, ready⟩ := CandidateLaterSegments.execute M shifted l firstValues
  let joining := CandidateOutputJoin.evaluate M 131072 u
  let v := joining.val
  have rv := pin
    (show Trace (model M) bounds (CandidateOutputJoin.code 131072).surfaceBody u v from
      ⟨joining.property, CandidateOutputJoin.safe M 131072 u bounds (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputJoin.source shifted)
  have joined := CandidateOutputJoin.words M 131072 u (by decide) ready
  have afterQuery := rc.concat (rd.concat (beforeConcat.concat (readValue.concat (rl.concat (ru.concat rv)))))
  have weight := keep (rb.concat afterQuery) (by cases shifted <;> decide +kernel) prepared.outputWeight
  obtain ⟨w, projection, _, zero⟩ := CandidateOutputProjection.execute M shifted bounds v joined weight
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let result := CandidateOutputStore.evaluate M 65536 w
  have last := pin
    (show Trace (model M) bounds (CandidateOutputStore.code 65536).surfaceBody w result.val from
      ⟨result.property, CandidateOutputStore.safe M 65536 w bounds
        (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputStore.source shifted)
  have at137 := extend 80 57 ra rb
  have at186 := extend 137 49 at137 rc
  have at311 := extend 186 125 at186 rd
  have at315 := extend 311 4 at311 re
  have at319 := extend 315 4 at315 rf
  have at329 := extend 319 10 at319 rg
  have at334 := extend 329 5 at329 rh
  have at339 := extend 334 5 at334 ri
  have at343 := extend 339 4 at339 rj
  have at381 := extend 343 38 at343 rk
  have at385 := extend 381 4 at381 rl
  have at497 := extend 385 112 at385 ru
  have at502 := extend 497 5 at497 rv
  have at510 := extend 502 8 at502 projection
  have at514 := extend 510 4 at510 last
  have whole : (body shifted).take 514 = body shifted := by
    rw [← SourceLayout.candidate_length shifted, List.take_length]
  exact ⟨result.val, pin at514 whole, CandidateOutputStore.words M 65536 w zero (by decide)⟩

#axiomsClean keep
#axiomsClean keep_zero
#axiomsClean keep_heads
#axiomsClean keep_packed
#axiomsClean extend
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateExecution
