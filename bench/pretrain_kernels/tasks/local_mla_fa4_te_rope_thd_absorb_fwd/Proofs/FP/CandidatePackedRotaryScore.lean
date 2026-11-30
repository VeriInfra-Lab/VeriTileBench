import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidatePackedRotaryScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateRotationWords (ZeroMemory)
open CandidateRotaryPack
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

private theorem partition (shifted : Bool) :
    ((body shifted).drop 315).take 5 ++
      (((body shifted).drop 320).take 5 ++ ((body shifted).drop 325).take 4) =
    ((body shifted).drop 315).take 14 := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.candidateBody
  QueryPack.evaluate KeyPack.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : ZeroMemory s "candidate_vadd_5" 512) (key : ZeroMemory s "candidate_vadd_6" 64) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 315 |>.take 14) s t ∧
      (∀ h : Fin 8, t.mem "candidate_vbmm_3" (h.val * 2304) = fp zero32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_28" → r ≠ "candidate_vto_copy_29" →
        r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i) := by
  let M := TrigonometricProfile.primitive rest
  let a := (QueryPack.evaluate M 24576 s).val
  let b := (KeyPack.evaluate M 3072 a).val
  have queryTrace := pin
    (QueryPack.trace M 24576 s limits (by decide) (by decide +kernel) (by decide +kernel))
    (QueryPack.source shifted)
  have keyTrace := pin
    (KeyPack.trace M 3072 a limits (by decide) (by decide +kernel) (by decide +kernel))
    (KeyPack.source shifted)
  have keyReady : ZeroMemory a "candidate_vadd_6" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := key i hi
    exact ⟨sign, (QueryPack.frame M 24576 s "candidate_vadd_6" i (Or.inl (by decide))).trans word⟩
  have packedQuery := CandidateRotaryPack.query M 24576 s (by decide) query
  have packedKey := CandidateRotaryPack.key M 3072 a (by decide) keyReady
  have ready : CandidateRotaryPack.QueryOrigin b := by
    intro head lane
    obtain ⟨sign, word⟩ := packedQuery head lane
    exact ⟨sign, (KeyPack.frame M 3072 a "candidate_vto_copy_28" _ (Or.inl (by decide))).trans word⟩
  obtain ⟨t, score, values, frame⟩ := CandidateRotaryScore.execute M shifted b ready packedKey
  have ran := queryTrace.concat (keyTrace.concat score)
  refine ⟨t, pin ran (partition shifted), values, ?_⟩
  intro r i hq hk hs
  exact (frame r i hs).trans
    ((KeyPack.frame M 3072 a r i (Or.inl hk)).trans (QueryPack.frame M 24576 s r i (Or.inl hq)))

#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidatePackedRotaryScore
