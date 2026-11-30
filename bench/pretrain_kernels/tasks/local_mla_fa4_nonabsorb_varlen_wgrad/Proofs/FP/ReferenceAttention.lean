import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceScorePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QueryRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceObservedTail

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAnglesRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model headLane oldCausalWord fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Prepared)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev bounds := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.referenceBody

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i h => (preserved M r i code readonly s t ran.ran).trans (data i h)


private theorem preserve_prepared {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M bounds code s t) (data : Prepared "" s)
    (frames : (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3",
      "vto_copy_4", "vto_copy_5", "vto_copy_6"] : List RegionName).all
      (fun r => code.all (avoids r)) = Bool.true) : Prepared "" t :=
  ⟨keep ran (List.all_eq_true.mp frames _ (by decide)) data.input,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.queryProjection,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.queryGain,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.queryHeads,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.keyProjection,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.keyGain,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.keyHeads,
    keep ran (List.all_eq_true.mp frames _ (by decide)) data.outputWeight⟩

private theorem attention_layout :
    ((body Bool.false).drop 195).take 57 ++
      (((body Bool.false).drop 252).take 49 ++
        (((body Bool.false).drop 301).take 8 ++
          (((body Bool.false).drop 309).take 35 ++
            (((body Bool.false).drop 344).take 35 ++ ((body Bool.false).drop 379).take 45)))) =
      ((body Bool.false).drop 195).take 229 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (s : State Word) (incoming : Prepared "" s)
    (cosine sine : Nat → FP.Value .bf16)
    (cosWord : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sinWord : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds ((body Bool.false).drop 195 |>.take 229) s t ∧
      t.mem "vsoftmax" 0 = fp nan32 := by
  let M := TrigonometricProfile.primitive rest
  obtain ⟨c, query, qWords⟩ := QueryRun.reference M Bool.false s incoming
  have keyData := preserve_prepared query incoming (by decide +kernel)
  obtain ⟨d, key, latent, kWords⟩ := KeyRun.reference M Bool.false c keyData
  obtain ⟨e, heads, _, keyHeads⟩ := ReferenceKeyHeads.execute M Bool.false bounds d kWords
    (keep key (by decide +kernel) keyData.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have prefixHeads := query.concat (key.concat heads)
  have qAtE : MemoryAs e "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    keep (key.concat heads) (by decide +kernel) (fun i h => qWords i (by omega))
  have cosines := keep prefixHeads (by decide +kernel) cosWord
  have sines := keep prefixHeads (by decide +kernel) sinWord
  obtain ⟨f, rotateQ, qZero⟩ := ReferenceObservedTail.query_rotation rest Bool.false e qAtE
    cosine sine cosines sines cosFinite sinFinite
  obtain ⟨g, rotateK, kZero, _⟩ := ReferenceKeyRotation.execute rest Bool.false f
    (keep (heads.concat rotateQ) (by decide +kernel)
      (fun i h => latent i (by omega)))
    cosine sine
    (keep rotateQ (by decide +kernel) cosines)
    (keep rotateQ (by decide +kernel) sines) cosFinite sinFinite
  have qReady : ZeroMemory g "vcat_5" 64 := by
    intro i h
    obtain ⟨sign, word⟩ := qZero i h
    have readonly : (((body Bool.false).drop 344).take 35).all (avoids "vcat_5") = Bool.true := by decide +kernel
    exact ⟨sign, (preserved (TrigonometricProfile.backend rest) "vcat_5" i _ readonly f g rotateK.ran).trans word⟩
  have rotated := rotateQ.concat rotateK
  have beforeTail := prefixHeads.concat rotated
  obtain ⟨t, tail, out⟩ := ReferenceScorePrefix.execute rest Bool.false g
    (keep rotated (by decide +kernel) qAtE)
    (keep rotated (by decide +kernel) keyHeads) qReady kZero
    (keep beforeTail (by decide +kernel) mask)
  exact ⟨t, pin (query.concat (key.concat (heads.concat
    (rotateQ.concat (rotateK.concat tail))))) attention_layout, out⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttention
