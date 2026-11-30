import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessCandidateFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessCandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessHeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessCandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputStage83

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidateExecution

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionInputs (Inputs)
open ProjectionPrelude (bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

private abbrev M (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private theorem retain_prepared {s t : State Word} {writes : List (RegionName × Nat)}
    (frame : Frames writes s t)
    (away : ∀ p ∈ writes, p.1 ∉
      (["candidate_vcat", "candidate_vcat_1", "candidate_vbmm", "candidate_vto_copy_19",
        "candidate_vto_copy_5", "candidate_vto_copy_6"] : List RegionName))
    (prepared : WitnessCandidatePrepared.Prepared s) :
    WitnessCandidatePrepared.Prepared t :=
  ⟨keep frame (fun p h eq => away p h (by simp [← eq])) prepared.queryRotation,
   keep frame (fun p h eq => away p h (by simp [← eq])) prepared.keyRotation,
   keep frame (fun p h eq => away p h (by simp [← eq])) prepared.absorbedQuery,
   keep frame (fun p h eq => away p h (by simp [← eq])) prepared.keyLatent,
   keep frame (fun p h eq => away p h (by simp [← eq])) prepared.keyHeads,
   keep frame (fun p h eq => away p h (by simp [← eq])) prepared.outputWeight⟩

attribute [local irreducible] WitnessOutputPack.evaluate in
private theorem concat_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 1048576) (outFit : rows ≤ bounds "candidate_vcat_2")
    (complete : 4096 ≤ rows) (input : WitnessValueDot.FirstValueRows s) :
    ∃ t, Trace (M rest) bounds (WitnessOutputPack.code rows).surfaceBody s t ∧
      WitnessOutputPack.ObservedRows t ∧ Frames [("candidate_vcat_2",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := WitnessOutputPack.evaluate primitive rows s
  have ran : Trace (M rest) bounds (WitnessOutputPack.code rows).surfaceBody s next.val :=
    ⟨next.property, WitnessOutputPack.safe primitive rows s bounds
      (by decide +kernel) (by decide +kernel) fit outFit⟩
  have data := WitnessOutputPack.words primitive rows s input complete
  have frame := write_frame (WitnessOutputPack.frame primitive rows s)
  exact ⟨next.val,ran,data,frame⟩

attribute [local irreducible] OutputStage83.evaluate in
private theorem finish_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (outFit : rows ≤ bounds "out") (hasOutput : 0 < rows)
    (input : s.mem "candidate_vmm_7" 0 = bf plus16) :
    ∃ t, Trace (M rest) bounds (OutputStage83.code rows).surfaceBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := OutputStage83.evaluate primitive rows s
  have ran : Trace (M rest) bounds (OutputStage83.code rows).surfaceBody s next.val :=
    ⟨next.property, OutputStage83.safe primitive rows s bounds (by decide +kernel) fit outFit⟩
  exact ⟨next.val, ran, OutputStage83.words primitive rows s input hasOutput⟩

private theorem source :
    local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 260 ++ (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 260).take 75) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 335).take 8) ++
        (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 343).take 83) ++
          (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 426).take 5) ++
            (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 431).take 4) ++
              (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 435).take 8) ++
                ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 443).take 4))))))) = local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody := rfl

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (M rest) bounds local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepared, data⟩ := WitnessCandidatePrepared.execute rest s incoming
  obtain ⟨a, first, weights, firstFrame⟩ := WitnessCandidateFirst.execute rest p data
  obtain ⟨v, valueRun, firstValue, saved⟩ := WitnessValueDot.execute primitive bounds a weights
    (keep firstFrame (by decide) data.keyLatent) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have valueFrame : Frames [("candidate_vmm_4",524288)] a v := write_frame saved
  have fromPrepared := firstFrame.append valueFrame
  have secondData := retain_prepared fromPrepared (by decide +kernel) data
  obtain ⟨b, second, secondFrame⟩ := WitnessCandidateSecond.execute rest v secondData
  have preserved : WitnessValueDot.FirstValueRows b := fun g l =>
    (secondFrame "candidate_vmm_4" _ (fun d h => Or.inl (by
      have distinct : ∀ p ∈ WitnessCandidateSecond.writes, ("candidate_vmm_4" : RegionName) ≠ p.1 := by decide
      exact distinct d h))).trans (firstValue g l)
  obtain ⟨j, joinedCode, joined, joinFrame⟩ := concat_at rest b 1048576 (Nat.le_refl _)
    (by decide +kernel) (by decide) preserved
  have joinedRun := bind_trace joinedCode WitnessOutputPack.code_exact
  let attentionFrame := fromPrepared.append (secondFrame.append joinFrame)
  obtain ⟨h, headsRun, heads, headSaved⟩ := WitnessHeadOutput.execute primitive bounds j joined
    (keep attentionFrame (by decide +kernel) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have headFrame : Frames [("candidate_vbmm_3",262144)] j h := write_frame headSaved
  obtain ⟨o, outputRun, _, output⟩ := OutputProjection.runOutputCandidate76 primitive bounds h heads
    (keep (attentionFrame.append headFrame) (by decide +kernel) data.outputWeight)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, finishCode, observed⟩ := finish_at rest o 131072 (Nat.le_refl _)
    (by decide +kernel) (by decide) output
  have finished := bind_trace finishCode OutputStage83.code_exact
  exact ⟨t, bind_trace (prepared.concat (first.concat (valueRun.concat (second.concat
    (joinedRun.concat (headsRun.concat (outputRun.concat finished))))))) source, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidateExecution
