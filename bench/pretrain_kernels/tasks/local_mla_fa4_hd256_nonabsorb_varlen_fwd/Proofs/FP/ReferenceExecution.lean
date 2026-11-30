import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.RotaryStem
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceScore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 14000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev body := Kernels.original.surfaceBody

private theorem keep {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n word) :
    MemoryAs b r n word :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) limits body s t ∧
      t.mem "out" 0 = bf nan16 := by
  let M := GeometryBackend.geometricInput rest
  let A := primitive M
  obtain ⟨a, prior, data⟩ := RotaryStem.original rest s input
  have queryRotary : local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory a "vcat_4" 64 := by
    intro i inside
    simpa using data.queryRotated (0 : Fin 8) ⟨i, inside⟩
  have query : MemoryAs a "vmm_1" 192 QueryProjection.values :=
    fun i inside => data.query i (by omega)
  have key : MemoryAs a "vmm_3" 192 RotaryStem.referenceHeads :=
    fun i inside => data.keyHeads i (by omega)
  obtain ⟨b, pack, firstQ, firstK⟩ := ReferenceHeadConcat.execute A a query key queryRotary data.keyRotated
  obtain ⟨c, score, firstScore⟩ := ReferenceScore.execute A b limits firstQ firstK
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, logits, weights⟩ := ReferenceLogits.execute (profile (withSincos M)) c firstScore
    (keep (pack.concat score) (by decide +kernel) data.mask)
  have attention := pack.concat (score.concat logits)
  obtain ⟨t, suffix, out⟩ := ReferenceValue.execute A d (weights 0 (by decide))
    (keep attention (by decide +kernel) data.keyHeads) (keep attention (by decide +kernel) data.output)
  have at376 := concatenate_prefix (body := body) (offset := 366) (count := 10) prior pack
  have at380 := concatenate_prefix (body := body) (offset := 376) (count := 4) at376 score
  have at406 := concatenate_prefix (body := body) (offset := 380) (count := 26) at380 logits
  have allRemaining : (body.drop 406).take 21 = body.drop 406 := rfl
  exact ⟨t, concatenate_tail (body := body) (offset := 406) at406 (allRemaining ▸ suffix), out⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceExecution

