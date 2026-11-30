import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateForwardDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateSinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateJoinedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.OutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateHeadGradientWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open ReuseForwardSource (donorBody targetBody limits former slice names)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 12500000

abbrev Normalizers (s : State Word) := MemoryAs s "candidate_vcat_5" 2048 (fun i => lseCell (i / 8))
abbrev backend := local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate
abbrev routine (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))
private abbrev prefixNames := CandidatePrefixSource.names
private abbrev seed (s : State Word) := relabel names.symm s

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

theorem restore {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {old actual : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (binding : prefixNames.regions old = actual)
    (frame : code.all (avoids actual) = Bool.true)
    (data : MemoryAs (relabel prefixNames.symm s) old n f) : MemoryAs t actual n f :=
  keep ran frame
    (relabel_inverse prefixNames s ▸ target_memory (names := prefixNames) binding data)

private theorem donor_layout : slice donorBody 0 478 ++ slice donorBody 478 22 =
    donorBody.take 500 := rfl

private theorem target_layout : slice targetBody 0 478 ++ slice targetBody 478 22 =
    targetBody.take 500 := rfl

private theorem preparation_split : targetBody.take 266 ++ slice targetBody 266 234 =
    targetBody.take 500 := rfl

private theorem after_setup {M : Algebra Word} {s a t : State Word}
    (setup : Trace M limits (targetBody.take 266) s a)
    (whole : Trace M limits (targetBody.take 500) s t) :
    Trace M limits (slice targetBody 266 234) a t := by
  have execution := (preparation_split.symm ▸ whole).ran
  rw [run_append, setup.ran, Option.bind_some] at execution
  exact ⟨execution, ((Safety.traceSafeList_append M limits _ _ _).mp
    (preparation_split.symm ▸ whole).safe).2 a setup.ran⟩

private theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (donorBody.take 500) (seed s) t) :
    Trace M limits (targetBody.take 500) s (relabel names t) :=
  ReuseForwardSource.transfer M _ _ s t
    (donor_layout ▸ target_layout ▸ ReuseForwardSource.join
      ReuseForwardSource.Attention.correspondence ReuseForwardSource.OutputProjection.correspondence)
    (donor_layout ▸ append
      (ReuseForwardSource.Attention.bounded M) (ReuseForwardSource.OutputProjection.bounded M)) old

structure Ready (s : State Word) : Prop where
  casts : CandidateCasts.Inputs s
  normalizers : Normalizers s
  saved : local_mla_fa4_hd256_absorb_dx.CandidateSaved.Saved (relabel prefixNames.symm s)
  coefficients : local_mla_fa4_hd256_absorb_dx.CandidateHeadGradientWords.Coefficients s

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (upstream : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (targetBody.take 518) s t ∧ Ready t := by
  let op := routine rest
  let M := backend rest
  have sourceInputs : local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix.Inputs (seed s) :=
    ⟨source_memory (names := names) (source := "parameter0") (target := "parameter0") (by decide +kernel) input.wq,
      source_memory (names := names) (source := "parameter1") (target := "parameter1") (by decide +kernel) input.gq,
      source_memory (names := names) (source := "parameter2") (target := "parameter2") (by decide +kernel) input.projQ,
      source_memory (names := names) (source := "parameter3") (target := "parameter3") (by decide +kernel) input.wk,
      source_memory (names := names) (source := "parameter4") (target := "parameter4") (by decide +kernel) input.gk,
      source_memory (names := names) (source := "parameter5") (target := "parameter5") (by decide +kernel) input.projK,
      source_memory (names := names) (source := "parameter6") (target := "parameter6") (by decide +kernel) input.wo,
      source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) input.tokens⟩
  obtain ⟨old, before, seen⟩ := CandidateForwardDonor.through_projection op (seed s) sourceInputs
    (source_memory (names := names) (source := "parameter7") (target := "parameter7") (by decide +kernel) sink)
    (source_memory (names := names) (source := "input1") (target := "input1") (by decide +kernel) upstream)
  let a := relabel names old
  have through := transport M s old before
  obtain ⟨b, setup, heads, saved, _⟩ := CandidateSinkPreparation.execute (withLog op) s input upstream sink
  have suffix := after_setup (M := M) setup through
  have forProjection : CandidateJoinedHeads.Input a :=
    ⟨restore (actual := "candidate_vto_copy_21") suffix (by decide +kernel) (by decide +kernel) heads.coefficients,
      restore (actual := "candidate_vto_copy_5") suffix (by decide +kernel) (by decide +kernel) heads.keyHeads,
      restore (actual := "candidate_vmm_1") suffix (by decide +kernel) (by decide +kernel) heads.query,
      restore (actual := "candidate_vcat") suffix (by decide +kernel) (by decide +kernel) heads.queryRotary,
      restore (actual := "candidate_vcat_1") suffix (by decide +kernel) (by decide +kernel) heads.keyRotary⟩
  obtain ⟨t, projected, query, key, values⟩ := CandidateJoinedHeads.execute op a forProjection
  have retained := suffix.concat projected
  have known : local_mla_fa4_hd256_absorb_dx.CandidateSaved.Saved (relabel prefixNames.symm t) :=
    ⟨source_memory (names := prefixNames) (source := "candidate_vto_copy_16") (target := "candidate_vto_copy_18")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_18") retained (by decide +kernel) (by decide +kernel) saved.queryInput),
      source_memory (names := prefixNames) (source := "candidate_vrsqrt") (target := "candidate_vrsqrt")
        (by decide +kernel) (restore (actual := "candidate_vrsqrt") retained (by decide +kernel) (by decide +kernel) saved.queryNorm),
      source_memory (names := prefixNames) (source := "candidate_vto_copy_18") (target := "candidate_vto_copy_20")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_20") retained (by decide +kernel) (by decide +kernel) saved.keyInput),
      source_memory (names := prefixNames) (source := "candidate_vrsqrt_1") (target := "candidate_vrsqrt_1")
        (by decide +kernel) (restore (actual := "candidate_vrsqrt_1") retained (by decide +kernel) (by decide +kernel) saved.keyNorm),
      source_memory (names := prefixNames) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_1") retained (by decide +kernel) (by decide +kernel) saved.queryGain),
      source_memory (names := prefixNames) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_4") retained (by decide +kernel) (by decide +kernel) saved.keyGain),
      source_memory (names := prefixNames) (source := "candidate_vto_copy") (target := "candidate_vto_copy")
        (by decide +kernel) (restore (actual := "candidate_vto_copy") retained (by decide +kernel) (by decide +kernel) saved.queryWeight),
      source_memory (names := prefixNames) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_2") retained (by decide +kernel) (by decide +kernel) saved.queryHeads),
      source_memory (names := prefixNames) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3")
        (by decide +kernel) (restore (actual := "candidate_vto_copy_3") retained (by decide +kernel) (by decide +kernel) saved.keyWeight)⟩
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 500) (count := 18) through projected,
    ⟨⟨query, key, values,
        keep projected (by decide +kernel) (target_memory (names := names) (source := "candidate_vmm_8") (target := "candidate_vmm_8")
          (by decide +kernel) seen.upstream),
        keep projected (by decide +kernel) (target_memory (names := names) (source := "candidate_vbmm_3") (target := "candidate_vbmm_3")
          (by decide +kernel) seen.values)⟩,
      keep projected (by decide +kernel) (target_memory (names := names) (source := "candidate_vcat_5") (target := "candidate_vcat_5")
        (by decide +kernel) seen.lse),
      known, keep projected (by decide +kernel) forProjection.weights⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateForward
