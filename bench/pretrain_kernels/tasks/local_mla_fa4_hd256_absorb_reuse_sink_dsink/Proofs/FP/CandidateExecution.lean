import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueProductZero
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidatePostAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix (Inputs)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames
  (concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev limits := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev slice (start count : Nat) := (surface.drop start).take count
private abbrev configured := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog

private abbrev primitive (rest : Algebra Word) :=
  projectionRest (witnessRest (literalRest (withBf16Sums (withKeyWidth (configured rest)))))

private abbrev sink (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)

private abbrev gradient (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private abbrev normalizers (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 2048 (fun i => lseCell (i / 8))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i code frame s t ran.ran).trans (known i live)

private theorem checked {code : List ComputeStmt} {ports : List RegionName}
    (h : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (here : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp h r here

private theorem joined_frames :
    (["candidate_vlogsumexp", "candidate_vlogsumexp_1"] : List RegionName).all
      (fun r => (slice 478 5).all (avoids r)) = Bool.true := by decide +kernel

private theorem before_adjoint : slice 478 5 ++ slice 483 5 = slice 478 10 := rfl

private theorem saved_key_heads : (slice 478 10).all (avoids "candidate_vto_copy_5") = Bool.true := by
  decide +kernel

private theorem saved_joined_values : (slice 483 5).all (avoids "candidate_vcat_4") = Bool.true := by
  decide +kernel

private theorem before_projection : slice 478 10 ++ slice 488 4 = slice 478 14 := rfl

private theorem projection_frames :
    (["input1", "candidate_vto_copy_6"] : List RegionName).all
      (fun r => (slice 478 14).all (avoids r)) = Bool.true := by decide +kernel

private theorem after_projection : slice 478 14 ++ slice 492 8 = slice 478 22 := rfl

private theorem saved_sink : (slice 478 22).all (avoids "candidate_vto_copy_18") = Bool.true := by
  decide +kernel

private theorem saved_outputs :
    (["candidate_vbmm_3", "candidate_vcat_5"] : List RegionName).all
      (fun r => (slice 492 8).all (avoids r)) = Bool.true := by decide +kernel

private theorem adjoint_lse_frame : (slice 488 4).all (avoids "candidate_vcat_5") = Bool.true := by
  decide +kernel

private structure BackwardInputs (s : State Word) : Prop where
  upstream : gradient s "candidate_vmm_8" 524288
  values : gradient s "candidate_vbmm_3" 524288
  sink : sink s
  lse : normalizers s

attribute [local irreducible] Kernels.candidate in
private theorem post_attention (rest : Algebra Word) (start s : State Word)
    (inputs : CandidateScoreExecution.Ready start) (attention : CandidateAttention.Output start s)
    (upstream : gradient s "input1" 131072) :
    ∃ t, Trace (backend rest) limits (slice 478 22) s t ∧ BackwardInputs t := by
  obtain ⟨a, joinRun, values⟩ := CandidatePostAttention.values (primitive rest) s attention.firstValues attention.secondValues
  obtain ⟨b, lseRun, lse⟩ := CandidatePostAttention.normalizers (primitive rest) a
    (keep joinRun (checked joined_frames (by decide)) attention.firstLSE)
    (keep joinRun (checked joined_frames (by decide)) attention.secondLSE)
  have at488 := pin (joinRun.concat lseRun) before_adjoint
  have keys : MemoryAs s "candidate_vto_copy_5" 1835008 (fun i =>
      bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16)) :=
    fun i live => (attention.keyHeads i).trans (inputs.keyHeads i live)
  obtain ⟨c, adjointRun, adjoint⟩ := CandidateValueAdjoint.execute (primitive rest) b local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin.word
    (fun i _ => local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueProductZero.zero_product (local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin.row i))
    (keep lseRun saved_joined_values values) (keep at488 saved_key_heads keys)
  have at492 := pin (at488.concat adjointRun) before_projection
  have weights : gradient s "candidate_vto_copy_6" 1048576 :=
    fun i live => (attention.outputWeights i).trans (inputs.outputWeights i live)
  obtain ⟨t, gradientRun, upstreamWords⟩ := CandidateGradientProjection.execute (primitive rest) c
    (keep at492 (checked projection_frames (by decide)) upstream)
    (keep at492 (checked projection_frames (by decide)) weights)
  have ran := pin (at492.concat gradientRun) after_projection
  have sinkAt478 : sink s := fun i live => (attention.sink i).trans (inputs.sink i live)
  exact ⟨t, ran, ⟨upstreamWords, keep gradientRun (checked saved_outputs (by decide)) adjoint,
    keep ran saved_sink sinkAt478, keep gradientRun (checked saved_outputs (by decide))
      (keep adjointRun adjoint_lse_frame lse)⟩⟩

private theorem original_gradient_frame : (surface.take 478).all (avoids "input1") = Bool.true := by
  decide +kernel

attribute [local irreducible] Kernels.candidate in
private theorem through_projection (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (upstream : gradient s "input1" 131072) :
    ∃ t, Trace (backend rest) limits (surface.take 500) s t ∧ BackwardInputs t := by
  obtain ⟨a, scoreRun, memory, scores⟩ := CandidateScoreExecution.initial rest s inputs sinkInput upstream
  obtain ⟨b, attentionRun, rows⟩ := CandidateAttention.execute rest a memory scores
  have at478 := concatenate_prefix (body := surface) scoreRun attentionRun
  obtain ⟨t, backwardRun, result⟩ := post_attention rest a b memory rows
    (keep at478 original_gradient_frame upstream)
  exact ⟨t, concatenate_prefix (body := surface) at478 backwardRun, result⟩

private theorem first_gradient_frames :
    (["candidate_vmm_8", "candidate_vbmm_3", "candidate_vto_copy_18", "candidate_vcat_5"] : List RegionName).all
      (fun r => (slice 500 52).all (avoids r)) = Bool.true := by decide +kernel

private theorem second_gradient_frame : (slice 552 52).all (avoids "candidate_vneg") = Bool.true :=
  by decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (upstream : gradient s "input1" 131072) :
    ∃ t, Trace (backend rest) limits surface s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, throughProjection, initial⟩ := through_projection rest s inputs sinkInput upstream
  obtain ⟨b, firstRun, first⟩ := CandidateGradient.first rest a
    initial.upstream initial.values initial.sink initial.lse
  have firstRun' : Trace (backend rest) limits (slice 500 52) a b := firstRun
  obtain ⟨c, secondRun, second⟩ := CandidateGradient.second rest b
    (keep firstRun' (checked first_gradient_frames (by decide)) initial.upstream)
    (keep firstRun' (checked first_gradient_frames (by decide)) initial.values)
    (keep firstRun' (checked first_gradient_frames (by decide)) initial.sink)
    (keep firstRun' (checked first_gradient_frames (by decide)) initial.lse)
  have firstCell : MemoryAs b "candidate_vneg" 8 (fun _ => fp zero32.neg) := first
  have secondCell : MemoryAs c "candidate_vneg_1" 8 (fun _ => fp zero32.neg) := second
  obtain ⟨t, final, result⟩ := CandidateGradient.observed (primitive rest) c
    (keep secondRun second_gradient_frame firstCell) secondCell
  have at552 := concatenate_prefix (body := surface) throughProjection firstRun'
  have at604 := concatenate_prefix (body := surface) at552 secondRun
  exact ⟨t, concatenate_tail (body := surface) at604 final, result⟩

#axiomsClean post_attention
#axiomsClean through_projection
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateExecution
