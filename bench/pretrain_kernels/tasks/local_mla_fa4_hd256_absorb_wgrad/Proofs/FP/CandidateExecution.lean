import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (targetBody limits slice)
open CandidateProjections (keep)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6800000

private theorem frame {code : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (present : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r present

private theorem projection_frames :
    (["candidate_vmm_1", "candidate_vto_copy_20", "candidate_vcat", "candidate_vcat_1",
      "candidate_vto_copy_16", "candidate_vto_copy_6", "input1"] : List RegionName).all
        (fun r => (slice targetBody 256 16).all (avoids r)) = Bool.true := by decide +kernel

private theorem attention_frames :
    (["candidate_vbmm_5", "candidate_vmm_8", "candidate_vto_copy_20"] : List RegionName).all
      (fun r => (slice targetBody 272 154).all (avoids r)) = Bool.true := by decide +kernel

private theorem layout :
    slice targetBody 256 16 ++ slice targetBody 272 154 = slice targetBody 256 170 := rfl

private theorem keep_rotated {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits (slice targetBody 256 16) s t)
    (earlier : CandidateRotary.Ready s) : CandidateRotary.Ready t :=
  ⟨keep ran (frame projection_frames (by decide)) earlier.query,
    keep ran (frame projection_frames (by decide)) earlier.coefficients,
    keep ran (frame projection_frames (by decide)) earlier.queryRotary,
    keep ran (frame projection_frames (by decide)) earlier.keyRotary,
    keep ran (frame projection_frames (by decide)) earlier.keyHeads,
    keep ran (frame projection_frames (by decide)) earlier.outputWeight,
    keep ran (frame projection_frames (by decide)) earlier.gradient⟩

private abbrev tailNames := CandidateTailSource.names

private theorem tail_input (s : State Word) (forward : CandidateAttention.Ready s)
    (v : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16))
    (g : CandidateProjections.Gradient s) :
    local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardPass.Input (relabel tailNames.symm s) := by
  have query := source_memory (names := tailNames) (source := "candidate_vcat_5")
    (show tailNames.regions "candidate_vcat_5" = "candidate_vcat_3" by decide +kernel) forward.query
  have key := source_memory (names := tailNames) (source := "candidate_vcat_6")
    (show tailNames.regions "candidate_vcat_6" = "candidate_vcat_4" by decide +kernel) forward.key
  have value := source_memory (names := tailNames) (source := "candidate_vbmm_5")
    (show tailNames.regions "candidate_vbmm_5" = "candidate_vbmm_5" by decide +kernel) v
  have gradient := source_memory (names := tailNames) (source := "candidate_vmm_8")
    (show tailNames.regions "candidate_vmm_8" = "candidate_vmm_8" by decide +kernel) g
  have out := source_memory (names := tailNames) (source := "candidate_vcat_9")
    (show tailNames.regions "candidate_vcat_9" = "candidate_vcat_5" by decide +kernel) forward.values
  have lse := source_memory (names := tailNames) (source := "candidate_vcat_10")
    (show tailNames.regions "candidate_vcat_10" = "candidate_vcat_6" by decide +kernel) forward.normalizers
  exact ⟨⟨query, key, value, gradient, out⟩,
    local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNormalizeWords.normalizers _ lse⟩

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, setup, rotation⟩ := CandidateRotary.execute (withLog rest) s input gradient
  obtain ⟨b, projection, projectedGradient, keys, values⟩ :=
    CandidateProjections.execute (withLog rest) a rotation
  have projectedRotation := keep_rotated projection rotation
  obtain ⟨c, attention, forward⟩ := CandidateAttention.execute rest b projectedRotation keys (fun i h => values i h)
  have value : MemoryAs c "candidate_vbmm_5" 524288 (fun _ => bf plus16) :=
    keep attention (frame attention_frames (by decide)) (fun i h => values i h)
  have grad : CandidateProjections.Gradient c :=
    keep attention (frame attention_frames (by decide)) projectedGradient
  have coeff : local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTileWords.Coefficients (relabel tailNames.symm c) :=
    source_memory (names := tailNames) (source := "candidate_vto_copy_22") (by decide +kernel)
      (keep attention (frame attention_frames (by decide)) projectedRotation.coefficients)
  obtain ⟨t, tail, result⟩ := CandidateTailSource.execute rest c (tail_input c forward value grad) coeff
  have prepared : Trace (backend rest) limits (targetBody.take 256) s a := setup
  have middle := pin (projection.concat attention) layout
  have prefixRun := concatenate_prefix (body := targetBody) (offset := 256) (count := 170) prepared middle
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 426) prefixRun tail, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateExecution
