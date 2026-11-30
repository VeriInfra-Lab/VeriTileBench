import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateWeightTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardWeights (slice limits carry frameFor)
open CandidateBackwardProducts (KeyGradient ValueGradient)
open CandidateWeightTileWords (Coefficients)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

private abbrev body := Kernels.candidate.surfaceBody

private theorem first_gradients_frame :
    (["candidate_vto_copy_49", "candidate_vto_copy_50"] : List RegionName).all
      (fun r => (slice 565 109).all (avoids r)) = Bool.true := by decide +kernel

private theorem passes_keep_coefficients :
    (slice 456 218).all (avoids "candidate_vto_copy_22") = Bool.true := by decide +kernel

private theorem value_slices_frame :
    (["candidate_vto_copy_50", "candidate_vto_copy_59"] : List RegionName).all
      (fun r => (slice 674 5).all (avoids r)) = Bool.true := by decide +kernel

private theorem joined_key_frame :
    (slice 679 5).all (avoids "candidate_vcat_12") = Bool.true := by decide +kernel

private theorem join_frame :
    (slice 674 10).all (avoids "candidate_vto_copy_22") = Bool.true := by decide +kernel

private theorem weight_key_frame :
    (["candidate_vcat_13", "candidate_vto_copy_22"] : List RegionName).all
      (fun r => (slice 684 4).all (avoids r)) = Bool.true := by decide +kernel

private theorem weight_value_frame :
    (slice 688 4).all (avoids "candidate_vbmm_22") = Bool.true := by decide +kernel

private theorem passes_layout :
    slice 456 109 ++ slice 565 109 = slice 456 218 := rfl

private theorem join_layout :
    slice 674 5 ++ slice 679 5 = slice 674 10 := rfl

private theorem weights_layout :
    slice 684 4 ++ (slice 688 4 ++ (slice 692 5 ++ slice 697 4)) = body.drop 684 := rfl

private theorem backward_layout :
    slice 456 218 ++ (slice 674 10 ++ body.drop 684) = body.drop 456 := rfl

private structure Gradients (s : State Word) : Prop where
  firstKey : KeyGradient .first s
  firstValue : ValueGradient .first s
  secondKey : KeyGradient .second s
  secondValue : ValueGradient .second s

attribute [local irreducible] Kernels.candidate in
private theorem both_passes (rest : Algebra Word) (s : State Word) (input : CandidateBackwardPass.Input s) :
    ∃ t, Trace (backend rest) limits (slice 456 218) s t ∧ Gradients t := by
  obtain ⟨a, first, key, value, next⟩ := CandidateBackwardPass.execute rest .first s input
  obtain ⟨t, second, k, v, _⟩ := CandidateBackwardPass.execute rest .second a next
  exact ⟨t, pin (first.concat second) passes_layout,
    ⟨carry second (frameFor first_gradients_frame (by decide)) key,
      carry second (frameFor first_gradients_frame (by decide)) value,
      k, v⟩⟩

attribute [local irreducible] Kernels.candidate in
private theorem join_gradients (rest : Algebra Word) (s : State Word) (input : Gradients s) :
    ∃ t, Trace (backend rest) limits (slice 674 10) s t ∧
      CandidateWeightTileWords.Gradient t .key ∧ CandidateWeightTileWords.Gradient t .value := by
  obtain ⟨a, key, packedKey⟩ := CandidateGradientJoin.execute rest .key s input.firstKey input.secondKey
  have value0 := carry key (frameFor value_slices_frame (by decide)) input.firstValue
  have value1 := carry key (frameFor value_slices_frame (by decide)) input.secondValue
  obtain ⟨t, value, packedValue⟩ := CandidateGradientJoin.execute rest .value a value0 value1
  exact ⟨t, pin (key.concat value) join_layout, carry value joined_key_frame packedKey, packedValue⟩

attribute [local irreducible] Kernels.candidate in
private theorem weight_output (rest : Algebra Word) (s : State Word)
    (key : CandidateWeightTileWords.Gradient s .key) (value : CandidateWeightTileWords.Gradient s .value)
    (coefficients : Coefficients s) :
    ∃ t, Trace (backend rest) limits (body.drop 684) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyTrace, keyWords⟩ := CandidateWeightTileWords.execute rest .key s key coefficients
  obtain ⟨b, valueTrace, valueWords⟩ := CandidateWeightTileWords.execute rest .value a
    (carry keyTrace (frameFor weight_key_frame (by decide)) value)
    (carry keyTrace (frameFor weight_key_frame (by decide)) coefficients)
  obtain ⟨c, packedTrace, packedWords⟩ := CandidateGradientJoin.execute rest .pack b
    (carry valueTrace weight_value_frame keyWords) valueWords
  obtain ⟨t, finalTrace, out⟩ := CandidateGradientOutputStore.execute (backend rest) c plus16
    (packedWords 0 (by decide))
  exact ⟨t, pin (keyTrace.concat (valueTrace.concat (packedTrace.concat finalTrace))) weights_layout, out⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateBackwardPass.Input s)
    (coefficients : Coefficients s) :
    ∃ t, Trace (backend rest) limits (body.drop 456) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, passes, gradients⟩ := both_passes rest s input
  obtain ⟨b, joined, key, value⟩ := join_gradients rest a gradients
  have ready : Coefficients b :=
    carry joined join_frame (carry passes passes_keep_coefficients coefficients)
  obtain ⟨t, weights, out⟩ := weight_output rest b key value ready
  exact ⟨t, pin (passes.concat (joined.concat weights)) backward_layout, out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardExecution
