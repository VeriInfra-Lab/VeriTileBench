import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradients

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open CandidateForwardSource (donor target slice limits former)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 17500000

abbrev Coefficients (s : State Word) := MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => bf keyLatent)

theorem move_score {p : Renaming} {s : State Word} {r dest : RegionName} {query : Bool}
    (named : p.regions r = dest) (row : ScoreWords s r query) : ScoreWords (relabel p s) dest query := by
  intro i live
  obtain ⟨w, cell, prop⟩ := row i live
  refine ⟨w, ?_, prop⟩
  rw [← named]
  exact (relabel_mem p s r i).trans cell

theorem move_inputs {p : Renaming} {s : State Word}
    (q : p.regions "candidate_vcat_7" = "candidate_vcat_7")
    (k : p.regions "candidate_vcat_8" = "candidate_vcat_8")
    (v : p.regions "candidate_vbmm_6" = "candidate_vbmm_6")
    (u : p.regions "candidate_vmm_10" = "candidate_vmm_10")
    (o : p.regions "candidate_vcat_9" = "candidate_vcat_9")
    (l : p.regions "candidate_vcat_10" = "candidate_vcat_10")
    (d : CandidateBackwardReplay.Inputs s) : CandidateBackwardReplay.Inputs (relabel p s) :=
  ⟨⟨move_score q d.query, move_score k d.key, target_memory v d.value, target_memory u d.upstream⟩,
    target_memory o d.outputWord, target_memory l d.lse⟩

private theorem layout :
    slice target 320 26 ++ (slice target 346 201 ++ slice target 547 10) = slice target 320 237 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (divisor : (backend (withLog rest)).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend (withLog rest)) limits (target.take 557) s t ∧
      CandidateBackwardReplay.Inputs t ∧ Coefficients t := by
  let n := CandidateForwardSource.names
  let m := withLog rest
  let M := backend m
  obtain ⟨a, setup, projection, qZero, kZero⟩ := CandidatePrepared.execute m s inputs divisor
  let seed := relabel n.symm a
  obtain ⟨b, early, prepared⟩ := CandidateEarlySetup.afterPreparation m seed projection
    (source_memory (names := n) rfl (keep setup (by decide +kernel) gradient))
    (CandidatePrepared.zero_move (p := n.symm) rfl qZero)
    (CandidatePrepared.zero_move (p := n.symm) rfl kZero)
  obtain ⟨c, forward, values⟩ := CandidateSegmentForward.execute rest b prepared.query prepared.key prepared.values
  obtain ⟨d, joined, o, l⟩ := CandidateForwardJoin.execute m c values
  have attention := forward.concat joined
  have next : CandidateBackwardReplay.Inputs d :=
    ⟨⟨CandidateSegmentForward.keep_packed attention (by decide +kernel) prepared.query,
       CandidateSegmentForward.keep_packed attention (by decide +kernel) prepared.key,
       keep attention (by decide +kernel) prepared.values, keep attention (by decide +kernel) prepared.upstream⟩,
      o, l⟩
  let b' := relabel n b
  let c' := relabel n c
  let d' := relabel n d
  have earlyRun := CandidateForwardSource.Part1.execute M a b early
  have forwardRun := CandidateForwardSource.Part2.execute M b' c ((relabel_inverse n.symm b).symm ▸ forward)
  have joinRun := CandidateForwardSource.Part3.execute M c' d ((relabel_inverse n.symm c).symm ▸ joined)
  have ran := pin (earlyRun.concat (forwardRun.concat joinRun)) layout
  have norm := keep attention (by decide +kernel) prepared.projection.normalized
  exact ⟨d', concatenate_prefix (body := target) (offset := 320) (count := 237) setup ran,
    move_inputs rfl rfl rfl rfl rfl rfl next, target_memory (names := n) (by decide +kernel) norm⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForward
