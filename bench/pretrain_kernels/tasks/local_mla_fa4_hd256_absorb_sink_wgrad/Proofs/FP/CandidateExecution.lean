import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueProjection (outputWord)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardWeights (slice limits carry frameFor)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3800000

private abbrev body := Kernels.candidate.surfaceBody

private theorem projection_frames :
    (["candidate_vmm_1", "candidate_vto_copy_22", "candidate_vcat", "candidate_vcat_1",
      "candidate_vto_copy_18", "candidate_vto_copy_6", "candidate_vto_copy_14", "input1"] : List RegionName).all
        (fun r => (slice 266 16).all (avoids r)) = Bool.true := by decide +kernel

private theorem attention_frames :
    (["candidate_vbmm_5", "candidate_vmm_8", "candidate_vto_copy_22"] : List RegionName).all
      (fun r => (slice 282 174).all (avoids r)) = Bool.true := by decide +kernel

private theorem middle_layout :
    slice 266 16 ++ slice 282 174 = slice 266 190 := rfl

private theorem prepare_attention {rest : Algebra Word} {s t : State Word}
    (ran : Trace (backend rest) limits (slice 266 16) s t)
    (input : CandidateRotary.Ready s) : CandidateRotary.Ready t :=
  ⟨carry ran (frameFor projection_frames (by decide)) input.query,
    carry ran (frameFor projection_frames (by decide)) input.coefficients,
    carry ran (frameFor projection_frames (by decide)) input.queryRotary,
    carry ran (frameFor projection_frames (by decide)) input.keyRotary,
    carry ran (frameFor projection_frames (by decide)) input.keyHeads,
    carry ran (frameFor projection_frames (by decide)) input.outputWeight,
    carry ran (frameFor projection_frames (by decide)) input.sink,
    carry ran (frameFor projection_frames (by decide)) input.gradient⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, setup, prepared⟩ := CandidateRotary.execute (withLog rest) s input sink gradient
  obtain ⟨b, projection, dOut, k, v⟩ := CandidateProjections.execute (withLog rest) a prepared
  have p : Trace (backend rest) limits (slice 266 16) a b := projection
  have ready := prepare_attention (rest := rest) p prepared
  obtain ⟨c, attention, saved⟩ := CandidateForward.execute rest b ready dOut k v
  have savedV : MemoryAs c "candidate_vbmm_5" 524288 (fun _ => bf plus16) :=
    carry attention (frameFor attention_frames (by decide)) (fun i live => v i live)
  have savedGrad : CandidateProjections.Gradient c :=
    carry attention (frameFor attention_frames (by decide)) dOut
  have coefficients : CandidateWeightTileWords.Coefficients c :=
    carry attention (frameFor attention_frames (by decide)) ready.coefficients
  have cast : CandidateGradientCastPass.Input c := ⟨saved.query, saved.key, savedV, savedGrad, saved.values⟩
  have backward : CandidateBackwardPass.Input c :=
    ⟨cast, CandidateGradientNormalizeWords.normalizers c saved.lse⟩
  obtain ⟨t, tail, out⟩ := CandidateBackwardExecution.execute rest c backward coefficients
  have throughProjection : Trace (backend rest) limits (body.take 266) s a := setup
  have first : Trace (backend rest) limits (body.take 456) s c :=
    concatenate_prefix (body := body) throughProjection (pin (p.concat attention) middle_layout)
  exact ⟨t, concatenate_tail (body := body) first tail, out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateExecution
