import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateSinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.SinkCandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.Forward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.RotaryGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.NormalizationGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open CandidateTailSource (slice limits donorBody targetBody)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 13000000

private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))
private abbrev headNames := CandidatePrefixSource.names
private abbrev attentionNames := CandidateAttentionSource.names
private abbrev tailNames := CandidateTailSource.names

abbrev backend := local_mla_fa4_hd256_absorb_dx.CandidateExecution.backend

private theorem keep {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (ran : Trace M limits body s t) (frame : body.all (avoids r) = Bool.true)
    (data : MemoryAs s r n w) : MemoryAs t r n w :=
  fun i hi => (preserved M r i body frame s t ran.ran).trans (data i hi)

private theorem from_head {names : Renaming} {s : State Word} {old actual wanted : RegionName}
    {n : Nat} {w : Nat → Cell Word} (head : headNames.regions old = actual)
    (incoming : names.regions wanted = actual) (data : MemoryAs (relabel headNames.symm s) old n w) :
    MemoryAs (relabel names.symm s) wanted n w :=
  source_memory (names := names) incoming
    (relabel_inverse headNames s ▸ target_memory (names := headNames) head data)

private theorem after_attention {M : Algebra Word} {s t : State Word}
    {old actual : RegionName} {n : Nat} {w : Nat → Cell Word}
    (ran : Trace M limits (slice targetBody 266 190) s t)
    (head : headNames.regions old = actual) (tail : tailNames.regions old = actual)
    (frame : (slice targetBody 266 190).all (avoids actual) = Bool.true)
    (data : MemoryAs (relabel headNames.symm s) old n w) :
    MemoryAs (relabel tailNames.symm t) old n w :=
  source_memory (names := tailNames) tail (keep ran frame
    (relabel_inverse headNames s ▸ target_memory (names := headNames) head data))

private theorem donor_tail :
    slice donorBody 426 261 ++ (slice donorBody 687 124 ++
      (slice donorBody 811 171 ++ slice donorBody 982 9)) = donorBody.drop 426 := rfl

private theorem target_tail :
    slice targetBody 456 261 ++ (slice targetBody 717 124 ++
      (slice targetBody 841 171 ++ slice targetBody 1012 9)) = targetBody.drop 456 := rfl

private theorem transport_tail (M : Algebra Word) (s t : State Word)
    (proof : Trace M CandidateTailSource.former (donorBody.drop 426) (relabel tailNames.symm s) t) :
    Trace M limits (targetBody.drop 456) s (relabel tailNames t) := by
  have cor := CandidateTailSource.join CandidateTailSource.AttentionGradient.correspondence
    (CandidateTailSource.join CandidateTailSource.RotaryGradient.correspondence
      (CandidateTailSource.join CandidateTailSource.NormalizationGradient.correspondence
        CandidateTailSource.Write.correspondence))
  have bounded := append (CandidateTailSource.AttentionGradient.bounded M)
    (append (CandidateTailSource.RotaryGradient.bounded M)
      (append (CandidateTailSource.NormalizationGradient.bounded M) (CandidateTailSource.Write.bounded M)))
  exact CandidateTailSource.transfer M _ _ s t (donor_tail ▸ target_tail ▸ cor) (donor_tail ▸ bounded) proof

private theorem output_port (s : State Word) : (relabel tailNames s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨a, setup, heads, norms, storedSink⟩ := CandidateSinkPreparation.execute (withLog (configured rest)) s input gradient sink
  have forwardInput : local_mla_fa4_hd256_absorb_sink_wgrad.CandidateRotary.Ready (relabel attentionNames.symm a) :=
    ⟨from_head (actual := "candidate_vmm_1") (by decide +kernel) (by decide +kernel) heads.query,
      from_head (actual := "candidate_vto_copy_21") (by decide +kernel) (by decide +kernel) heads.coefficients,
      from_head (actual := "candidate_vcat") (by decide +kernel) (by decide +kernel) heads.queryRotary,
      from_head (actual := "candidate_vcat_1") (by decide +kernel) (by decide +kernel) heads.keyRotary,
      from_head (actual := "candidate_vto_copy_5") (by decide +kernel) (by decide +kernel) heads.keyHeads,
      from_head (actual := "candidate_vto_copy_6") (by decide +kernel) (by decide +kernel) heads.outputWeight,
      source_memory (names := attentionNames) (source := "candidate_vto_copy_14") (by decide +kernel) storedSink,
      from_head (actual := "input1") (by decide +kernel) (by decide +kernel) heads.gradient⟩
  obtain ⟨oldAttention, forward, observations⟩ := SinkCandidateForward.execute (configured rest)
    (relabel attentionNames.symm a) forwardInput
  let b := relabel attentionNames oldAttention
  have attention := CandidateAttentionSource.Forward.transport M a oldAttention forward
  have evidence : local_mla_fa4_hd256_absorb_dx.CandidateForward.Ready (relabel tailNames.symm b) :=
    ⟨source_memory (names := tailNames) (source := "candidate_vcat_3") (target := "candidate_vcat_5") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vcat_5") (target := "candidate_vcat_5") (by decide +kernel) observations.attention.query),
      source_memory (names := tailNames) (source := "candidate_vcat_4") (target := "candidate_vcat_6") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vcat_6") (target := "candidate_vcat_6") (by decide +kernel) observations.attention.key),
      source_memory (names := tailNames) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5") (by decide +kernel) observations.values),
      source_memory (names := tailNames) (source := "candidate_vmm_8") (target := "candidate_vmm_8") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vmm_8") (target := "candidate_vmm_8") (by decide +kernel) observations.gradient),
      source_memory (names := tailNames) (source := "candidate_vcat_5") (target := "candidate_vcat_9") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vcat_9") (target := "candidate_vcat_9") (by decide +kernel) observations.attention.values),
      source_memory (names := tailNames) (source := "candidate_vcat_6") (target := "candidate_vcat_10") (by decide +kernel)
        (target_memory (names := attentionNames) (source := "candidate_vcat_10") (target := "candidate_vcat_10") (by decide +kernel) observations.attention.lse)⟩
  have saved : local_mla_fa4_hd256_absorb_dx.CandidateSaved.Saved (relabel tailNames.symm b) :=
    ⟨after_attention (actual := "candidate_vto_copy_18") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.queryInput,
      after_attention (actual := "candidate_vrsqrt") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.queryNorm,
      after_attention (actual := "candidate_vto_copy_20") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.keyInput,
      after_attention (actual := "candidate_vrsqrt_1") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.keyNorm,
      after_attention (actual := "candidate_vto_copy_1") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.queryGain,
      after_attention (actual := "candidate_vto_copy_4") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.keyGain,
      after_attention (actual := "candidate_vto_copy") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.queryWeight,
      after_attention (actual := "candidate_vto_copy_2") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.queryHeads,
      after_attention (actual := "candidate_vto_copy_3") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) norms.keyWeight⟩
  have coefficients : local_mla_fa4_hd256_absorb_dx.CandidateHeadGradientWords.Coefficients (relabel tailNames.symm b) :=
    after_attention (actual := "candidate_vto_copy_5") attention (by decide +kernel) (by decide +kernel) (by decide +kernel) heads.keyHeads
  obtain ⟨oldResult, gradientTail, value⟩ := local_mla_fa4_hd256_absorb_dx.CandidateExecution.execute_prepared rest
    (relabel tailNames.symm b) saved evidence coefficients
  have tail := transport_tail M b oldResult gradientTail
  have first : Trace M limits (targetBody.take 266) s a := setup
  have throughForward := concatenate_prefix (body := targetBody) (offset := 266) (count := 190) first attention
  exact ⟨relabel tailNames oldResult, concatenate_tail (body := targetBody) (offset := 456) throughForward tail,
    (output_port oldResult).trans value⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateExecution
