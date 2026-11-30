import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (Kernels.candidate.surfaceBody.drop offset).take count

private theorem layout :
    slice 320 21 ++ (slice 341 36 ++ slice 377 21) = slice 320 78 := rfl

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (cells : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (cells i live)

private theorem checked {code : List ComputeStmt} {ports : List RegionName}
    (check : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (used : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp check r used

private theorem first_frames :
    (["candidate_vcat_2", "candidate_vcat_3"] : List RegionName).all
      (fun r => (slice 320 21).all (avoids r)) = Bool.true := by decide +kernel

private theorem sink_frame :
    (slice 320 21 ++ slice 341 36).all (avoids "candidate_vto_copy_18") = Bool.true := by decide +kernel

private theorem first_probability_frame :
    (slice 341 36 ++ slice 377 21).all (avoids "candidate_vsoftmax") = Bool.true := by decide +kernel

private theorem weights_frame :
    (["candidate_vbmm_1", "candidate_vto_copy_6"] : List RegionName).all
      (fun r => (slice 320 78).all (avoids r)) = Bool.true := by decide +kernel

structure Output (s : State Word) : Prop where
  firstProbability : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell
  secondProbability : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell
  valueProjection : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  outputWeights : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateScoreExecution.Ready s) :
    ∃ t, Trace (model rest) limits (slice 320 78) s t ∧ Output t := by
  obtain ⟨a, firstRun, first⟩ := CandidateNormalization.first.execute rest s input.scores input.sink
  obtain ⟨b, scoreRun, scores⟩ := CandidateSecondScore.execute rest a
    (keep firstRun (checked first_frames (by decide)) input.query)
    (keep firstRun (checked first_frames (by decide)) input.keys)
  obtain ⟨t, secondRun, second⟩ := CandidateNormalization.second.execute rest b scores
    (keep (firstRun.concat scoreRun) sink_frame input.sink)
  have afterFirst := scoreRun.concat secondRun
  have ran := pin (firstRun.concat afterFirst) layout
  exact ⟨t, ran, ⟨keep afterFirst first_probability_frame first, second,
    keep ran (checked weights_frame (by decide)) input.values,
    keep ran (checked weights_frame (by decide)) input.outputWeights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateAttention
