import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePackedRotaryScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentQueryPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentKeyPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLatentDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAttentionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateRotationWords (ZeroMemory)
open AttentionPrefixFrame (keep extend)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 23000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

structure Result (s : State Word) : Prop where
  rotary : ∀ h : Fin 8, s.mem "candidate_vbmm_3" (h.val * 2304) = fp zero32
  latent : MemoryAs s "candidate_vmm_3" 18432 (fun _ => fp scoreWord)
  values : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem keep_zeros {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace M limits code s t)
    (readonly : code.all (avoids r) = Bool.true) (data : ZeroMemory s r n) :
    ZeroMemory t r n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  exact ⟨sign, (preserved M r i code readonly s t ran.ran).trans word⟩

attribute [local irreducible] SourceLayout.candidateBody CandidateLatentQueryPack.evaluate
  CandidateLatentKeyPack.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).take 347) s t ∧ Result t := by
  let m := TrigonometricProfile.primitive rest
  obtain ⟨p, runP, prepared⟩ :=
    ProjectionRun.candidate shifted (TrigonometricProfile.withSincos rest) s input
  obtain ⟨a, runA, projected⟩ := ProjectedRun.candidate m shifted p divisor prepared
  obtain ⟨b, runB, qZero, kZero⟩ := CandidateRotaryPrefix.execute rest shifted a
    (fun i hi => projected.query i (hi.trans (by decide : 1536 < 196608)))
    (fun i hi => projected.latent i (hi.trans (by decide : 576 < 73728)))
  obtain ⟨c, runC, absorbed, _⟩ := CandidateAbsorbedQuery.execute m shifted limits b
    (keep runB (by cases shifted <;> decide +kernel) projected.query)
    (keep runB (by cases shifted <;> decide +kernel) projected.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, runD, score, _⟩ := CandidatePackedRotaryScore.execute rest shifted c
    (keep_zeros runC (by cases shifted <;> decide +kernel) qZero)
    (keep_zeros runC (by cases shifted <;> decide +kernel) kZero)
  let qp := CandidateLatentQueryPack.evaluate m 196608 d
  let e := qp.val
  have runQ : Trace (TrigonometricProfile.backend rest) limits (CandidateLatentQueryPack.code 196608).surfaceBody d e :=
    ⟨qp.property, CandidateLatentQueryPack.safe m 196608 d limits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have leftWidened := CandidateLatentQueryPack.words m 196608 d (by decide)
    (keep runD (by cases shifted <;> decide +kernel) absorbed)
  let kp := CandidateLatentKeyPack.evaluate m 24576 e
  let f := kp.val
  have runK : Trace (TrigonometricProfile.backend rest) limits (CandidateLatentKeyPack.code 24576).surfaceBody e f :=
    ⟨kp.property, CandidateLatentKeyPack.safe m 24576 e limits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have castQ := pin runQ (CandidateLatentQueryPack.source shifted)
  have castK := pin runK (CandidateLatentKeyPack.source shifted)
  have beforeKey := runB.concat (runC.concat (runD.concat castQ))
  have rightWidened := CandidateLatentKeyPack.words m 24576 e (by decide)
    (keep beforeKey (by cases shifted <;> decide +kernel) projected.normalized)
  obtain ⟨t, runT, latentScore, _⟩ := CandidateLatentDot.execute m shifted limits f
    (keep castK (by cases shifted <;> decide +kernel) leftWidened) rightWidened
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have afterRotary := castQ.concat (castK.concat runT)
  have afterProjection := runB.concat (runC.concat (runD.concat afterRotary))
  have at186 := extend 80 106 runP runA
  have at311 := extend 186 125 at186 runB
  have at315 := extend 311 4 at311 runC
  have at329 := extend 315 14 at315 runD
  have at334 := extend 329 5 at329 castQ
  have at339 := extend 334 5 at334 castK
  have at347 := extend 339 8 at339 runT
  exact ⟨t, at347,
    { rotary := fun h => (preserved (TrigonometricProfile.backend rest) "candidate_vbmm_3" _
        _ (by cases shifted <;> decide +kernel) d t afterRotary.ran).trans (score h)
      latent := latentScore
      values := keep afterProjection (by cases shifted <;> decide +kernel) projected.normalized
      keyHeads := keep afterProjection (by cases shifted <;> decide +kernel) projected.keyHeads
      outputWeight := keep afterProjection (by cases shifted <;> decide +kernel) projected.outputWeight }⟩

#axiomsClean keep_zeros
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAttentionPrefix
