import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden65
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden66
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden68
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden69
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot70
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot67
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage71
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage72
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage73
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage74
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage75
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage76
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage77
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage78
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardSecondScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open ProjectionPrelude (bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private abbrev M (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))


attribute [local irreducible] CandidateWiden65.evaluate in
private theorem step65_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (rows : Nat) (fit : rows ≤ 65536) (out : rows ≤ bounds "candidate_vto_copy_25") :
    ∃ t, Trace (M rest) bounds (CandidateWiden65.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_25" rows (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_25",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden65.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden65.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden65.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden65.words primitive rows s fit input, write_frame (CandidateWiden65.frame primitive rows s)⟩

private theorem step65 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 343).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_25" 65536 (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_25",65536)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step65_at rest s input 65536 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden65.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden66.evaluate in
private theorem step66_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (rows : Nat) (fit : rows ≤ 8192) (out : rows ≤ bounds "candidate_vto_copy_26") :
    ∃ t, Trace (M rest) bounds (CandidateWiden66.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_26" rows (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_26",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden66.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden66.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden66.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden66.words primitive rows s fit input, write_frame (CandidateWiden66.frame primitive rows s)⟩

private theorem step66 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 348).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_26" 8192 (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_26",8192)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step66_at rest s input 8192 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden66.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden68.evaluate in
private theorem step68_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord))
    (rows : Nat) (fit : rows ≤ 524288) (out : rows ≤ bounds "candidate_vto_copy_27") :
    ∃ t, Trace (M rest) bounds (CandidateWiden68.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_27" rows (LatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden68.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden68.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden68.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden68.words primitive rows s fit input, write_frame (CandidateWiden68.frame primitive rows s)⟩

private theorem step68 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_27" 524288 (LatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",524288)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step68_at rest s input 524288 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden68.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden69.evaluate in
private theorem step69_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (rows : Nat) (fit : rows ≤ 65536) (out : rows ≤ bounds "candidate_vto_copy_28") :
    ∃ t, Trace (M rest) bounds (CandidateWiden69.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_28" rows (fun _ => LatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden69.evaluate primitive rows s
  have ran : Trace (M rest) bounds (CandidateWiden69.code rows).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden69.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, CandidateWiden69.words primitive rows s fit input, write_frame (CandidateWiden69.frame primitive rows s)⟩

private theorem step69 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 362).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_28" 65536 (fun _ => LatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",65536)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step69_at rest s input 65536 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran CandidateWiden69.code_exact, data, frame⟩



private abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem stem_layout :
    ((body.drop 343).take 5) ++ (((body.drop 348).take 5) ++ (((body.drop 353).take 4) ++ (((body.drop 357).take 5) ++ (((body.drop 362).take 5) ++ (((body.drop 367).take 8)))))) =
      (body.drop 343).take 32 := rfl

theorem stem (rest : Algebra Word) (s : State Word) (data : CandidateRotaryAndAbsorption.Prepared s) :
    ∃ t, Trace (M rest) bounds ((body.drop 343).take 32) s t ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vmm_5" 131072 (fun _ => fp scoreWord) := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨s65,ran65,words65,frame65⟩ := step65 rest s data.queryRotation
  obtain ⟨s66,ran66,words66,frame66⟩ := step66 rest s65 (keep frame65 (by decide) data.keyRotation)
  obtain ⟨s67,ran67,saved67,words67⟩ := RotaryDot67.execute primitive bounds s66
    (keep frame66 (by decide) words65) words66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame67 : Frames [("candidate_vbmm_2",131072)] s66 s67 := write_frame saved67
  obtain ⟨s68,ran68,words68,frame68⟩ := step68 rest s67
    (keep (frame65.append (frame66.append frame67)) (by decide) data.absorbedQuery)
  obtain ⟨s69,ran69,words69,frame69⟩ := step69 rest s68
    (keep (frame65.append (frame66.append (frame67.append frame68))) (by decide) data.keyLatent)
  obtain ⟨s70,ran70,words70,saved70⟩ := LatentDot70.execute primitive bounds s69
    (keep frame69 (by decide) words68) words69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s70, bind_trace (ran65.concat (ran66.concat (ran67.concat (ran68.concat (ran69.concat (ran70)))))) stem_layout,
    fun i live => (saved70 "candidate_vbmm_2" i (Or.inl (by decide))).trans
      (keep (frame68.append frame69) (by decide) words67 i live), words70⟩

#axiomsClean stem

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardSecondScores
