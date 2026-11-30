import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ConcatReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.HeadReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SourceBinding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidatePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs bounds bind_trace keep write_frame)
open NormalizationWords (withKeyWidth)
open CandidatePreparation (forward Prepared)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 18000000

private theorem source :
    CandidatePreparation.preparation ++ (((forward.drop 260).take 75) ++
      (((forward.drop 335).take 8) ++ (((forward.drop 343).take 83) ++
        (((forward.drop 426).take 5) ++ ((forward.drop 431).take 4))))) =
    SourceBinding.candidateForwardPrefix := rfl

private theorem retain_prepared {s t : State Word} {writes : List (RegionName × Nat)}
    (frame : Frames writes s t)
    (away : ∀ p ∈ writes, p.1 ∉
      (["candidate_vcat", "candidate_vcat_1", "candidate_vbmm", "candidate_vto_copy_19",
        "candidate_vto_copy_5"] : List RegionName))
    (data : Prepared s) : Prepared t :=
  ⟨keep frame (fun p h eq => away p h (by simp [← eq])) data.queryRotation,
   keep frame (fun p h eq => away p h (by simp [← eq])) data.keyRotation,
   keep frame (fun p h eq => away p h (by simp [← eq])) data.absorbedQuery,
   keep frame (fun p h eq => away p h (by simp [← eq])) data.keyLatent,
   keep frame (fun p h eq => away p h (by simp [← eq])) data.keyHeads⟩

attribute [local irreducible] OutputStage80.evaluate in
private theorem concat_values (rest : Algebra Word) (s : State Word)
    (first : ValueReadback.ZeroProducts s "candidate_vmm_4" 524288)
    (second : ValueReadback.ZeroProducts s "candidate_vmm_6" 524288) :
    ∃ t, Trace (model rest) bounds ((forward.drop 426).take 5) s t ∧
      ValueReadback.ZeroProducts t "candidate_vcat_2" 1048576 ∧ Frames [("candidate_vcat_2",1048576)] s t := by
  let next := OutputStage80.evaluate rest 1048576 s
  have ran : Trace (model rest) bounds (OutputStage80.code 1048576).surfaceBody s next.val :=
    ⟨next.property, OutputStage80.safe rest 1048576 s bounds
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  exact ⟨next.val, bind_trace ran OutputStage80.code_exact, ConcatReadback.words rest 1048576 s first second,
    write_frame (OutputStage80.frame rest 1048576 s)⟩

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds SourceBinding.candidateForwardPrefix s t ∧
      MemoryAs t "candidate_vbmm_3" 262144 (fun _ => bf plus16) := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepared, data⟩ := CandidatePreparation.execute rest s incoming
  obtain ⟨a, first, weights, firstFrame⟩ := CandidateFirst.execute rest p data
  obtain ⟨v, valueRun, firstValue, saved⟩ := ValueReadback.execute_first primitive bounds a weights
    (keep firstFrame (by decide) data.keyLatent) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have valueFrame : Frames [("candidate_vmm_4",524288)] a v := write_frame saved
  have fromPrepared := firstFrame.append valueFrame
  have secondData := retain_prepared fromPrepared (by decide +kernel) data
  obtain ⟨b, second, secondValue, secondFrame⟩ := CandidateSecond.execute rest v secondData
  have preserved : ValueReadback.ZeroProducts b "candidate_vmm_4" 524288 := by
    intro off inside
    have distinct : ∀ p ∈ CandidateSecond.writes, ("candidate_vmm_4" : RegionName) ≠ p.1 := by decide
    rw [secondFrame "candidate_vmm_4" off (fun d h => Or.inl (distinct d h))]
    exact firstValue off inside
  obtain ⟨j, joinedRun, joined, joinFrame⟩ := concat_values primitive b preserved secondValue
  let attentionFrame := fromPrepared.append (secondFrame.append joinFrame)
  obtain ⟨h, headsRun, heads, _⟩ := HeadReadback.execute primitive bounds j joined
    (keep attentionFrame (by decide +kernel) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h, bind_trace (prepared.concat (first.concat (valueRun.concat (second.concat
    (joinedRun.concat headsRun))))) source, HeadReadback.flat_words heads⟩

#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidatePrefix
