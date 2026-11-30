import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SecondScoreReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden50
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden51
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden53
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden54
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden65
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden66
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden68
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden69
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot55
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot70
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot52
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot67
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreAddition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage71
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateUnscaledScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_bi_linear_o_wgrad.CandidatePreparation (forward)
open ProjectionPrelude (bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 23000000

namespace First

private abbrev M (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private def Reads (rest : Algebra Word) (s : State Word) (source : List ComputeStmt)
    (port : RegionName) (width : Nat) (P : State Word → Prop) : Prop :=
  ∃ t, Trace (M rest) bounds source s t ∧ P t ∧ Frames [(port,width)] s t

private theorem bind {rest : Algebra Word} {code source : List ComputeStmt}
    {s : State Word} {r : RegionName} {size : Nat} {P : State Word → Prop}
    (known : Reads rest s code r size P) (sourceMatches : code = source) :
    Reads rest s source r size P := sourceMatches ▸ known


attribute [local irreducible] CandidateWiden50.evaluate in
private theorem step50 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    Reads rest s ((forward.drop 260).take 5) "candidate_vto_copy_20" 65536 (fun t => MemoryAs t "candidate_vto_copy_20" 65536 (fun _ => fp zero32)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden50.evaluate primitive 65536 s
  have ran : Trace (M rest) bounds (CandidateWiden50.code 65536).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden50.safe primitive 65536 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_20" 65536 (fun _ => fp zero32) :=
    CandidateWiden50.words primitive 65536 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_20",65536)] s next.val :=
    write_frame (CandidateWiden50.frame primitive 65536 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden50.code_exact


attribute [local irreducible] CandidateWiden51.evaluate in
private theorem step51 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    Reads rest s ((forward.drop 265).take 5) "candidate_vto_copy_21" 8192 (fun t => MemoryAs t "candidate_vto_copy_21" 8192 (fun _ => fp zero32)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden51.evaluate primitive 8192 s
  have ran : Trace (M rest) bounds (CandidateWiden51.code 8192).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden51.safe primitive 8192 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_21" 8192 (fun _ => fp zero32) :=
    CandidateWiden51.words primitive 8192 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_21",8192)] s next.val :=
    write_frame (CandidateWiden51.frame primitive 8192 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden51.code_exact


attribute [local irreducible] CandidateWiden53.evaluate in
private theorem step53 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord)) :
    Reads rest s ((forward.drop 274).take 5) "candidate_vto_copy_22" 524288 (fun t => MemoryAs t "candidate_vto_copy_22" 524288 (LatentDot55.queryWordAt)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden53.evaluate primitive 524288 s
  have ran : Trace (M rest) bounds (CandidateWiden53.code 524288).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden53.safe primitive 524288 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_22" 524288 (LatentDot55.queryWordAt) :=
    CandidateWiden53.words primitive 524288 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_22",524288)] s next.val :=
    write_frame (CandidateWiden53.frame primitive 524288 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden53.code_exact


attribute [local irreducible] CandidateWiden54.evaluate in
private theorem step54 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    Reads rest s ((forward.drop 279).take 5) "candidate_vto_copy_23" 65536 (fun t => MemoryAs t "candidate_vto_copy_23" 65536 (fun _ => LatentDot55.latentWord)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden54.evaluate primitive 65536 s
  have ran : Trace (M rest) bounds (CandidateWiden54.code 65536).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden54.safe primitive 65536 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_23" 65536 (fun _ => LatentDot55.latentWord) :=
    CandidateWiden54.words primitive 65536 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vto_copy_23",65536)] s next.val :=
    write_frame (CandidateWiden54.frame primitive 65536 s)
  exact bind ⟨next.val,ran,data,frame⟩ CandidateWiden54.code_exact


attribute [local irreducible] ScoreAddition.evaluate in
private theorem step56 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_1" 131072 (fun _ => fp zero32)) (input1 : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord)) :
    Reads rest s ((forward.drop 292).take 5) "candidate_vadd_6" 131072 (fun t => MemoryAs t "candidate_vadd_6" 131072 (fun _ => fp scoreWord)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreAddition.evaluate primitive 131072 s
  have ran : Trace (M rest) bounds (ScoreAddition.code 131072).surfaceBody s next.val :=
    ⟨next.property, ScoreAddition.safe primitive 131072 s bounds (by decide +kernel) (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vadd_6" 131072 (fun _ => fp scoreWord) :=
    ScoreAddition.words primitive 131072 s (Nat.le_refl _) input0 input1
  have frame : Frames [("candidate_vadd_6",131072)] s next.val :=
    write_frame (ScoreAddition.frame primitive 131072 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreAddition.code_exact
private theorem source_layout :
    (forward.drop 260).take 5 ++ ((forward.drop 265).take 5 ++ ((forward.drop 270).take 4 ++ ((forward.drop 274).take 5 ++ ((forward.drop 279).take 5 ++ ((forward.drop 284).take 8 ++ ((forward.drop 292).take 5)))))) =
    (forward.drop 260).take 37 := rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :

    ∃ t, Trace (M rest) bounds ((forward.drop 260).take 37) s t ∧
      MemoryAs t "candidate_vadd_6" 131072 (fun _ => fp scoreWord) := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨s50, ran50, words50, frame50⟩ := step50 rest s queryRotation
  obtain ⟨s51, ran51, words51, frame51⟩ := step51 rest s50 (keep frame50 (by decide) keyRotation)
  obtain ⟨s52, ran52, saved52, words52⟩ := RotaryDot52.execute primitive bounds s51
    (keep frame51 (by decide) words50) words51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame52 : Frames [("candidate_vbmm_1",131072)] s51 s52 := write_frame saved52
  obtain ⟨s53, ran53, words53, frame53⟩ := step53 rest s52 (keep (frame50.append (frame51.append frame52)) (by decide) absorbedQuery)
  obtain ⟨s54, ran54, words54, frame54⟩ := step54 rest s53 (keep (frame50.append (frame51.append (frame52.append frame53))) (by decide) keyLatent)
  obtain ⟨s55, ran55, words55, saved55⟩ := LatentDot55.execute primitive bounds s54
    (keep frame54 (by decide) words53) words54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame55 : Frames [("candidate_vmm_3",131072)] s54 s55 := write_frame saved55
  obtain ⟨s56, ran56, words56, frame56⟩ := step56 rest s55 (keep (frame53.append (frame54.append frame55)) (by decide) words52) words55
  exact ⟨s56, bind_trace (ran50.concat (ran51.concat (ran52.concat (ran53.concat (ran54.concat (ran55.concat (ran56))))))) source_layout, words56⟩

#axiomsClean execute
end First

namespace Second

private abbrev M (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))


attribute [local irreducible] CandidateWiden65.evaluate in
private theorem step65 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 343).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_25" 65536 (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_25",65536)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden65.evaluate primitive 65536 s
  have ran : Trace (M rest) bounds (CandidateWiden65.code 65536).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden65.safe primitive 65536 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_25" 65536 (fun _ => fp zero32) :=
    CandidateWiden65.words primitive 65536 s (Nat.le_refl _) input
  have frame : Frames [("candidate_vto_copy_25",65536)] s next.val :=
    write_frame (CandidateWiden65.frame primitive 65536 s)
  exact ⟨next.val, bind_trace ran CandidateWiden65.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden66.evaluate in
private theorem step66 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 348).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_26" 8192 (fun _ => fp zero32) ∧ Frames [("candidate_vto_copy_26",8192)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden66.evaluate primitive 8192 s
  have ran : Trace (M rest) bounds (CandidateWiden66.code 8192).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden66.safe primitive 8192 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_26" 8192 (fun _ => fp zero32) :=
    CandidateWiden66.words primitive 8192 s (Nat.le_refl _) input
  have frame : Frames [("candidate_vto_copy_26",8192)] s next.val :=
    write_frame (CandidateWiden66.frame primitive 8192 s)
  exact ⟨next.val, bind_trace ran CandidateWiden66.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden68.evaluate in
private theorem step68 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (AbsorbedQuery.outputWord)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 357).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_27" 524288 (LatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",524288)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden68.evaluate primitive 524288 s
  have ran : Trace (M rest) bounds (CandidateWiden68.code 524288).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden68.safe primitive 524288 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_27" 524288 (LatentDot70.queryWordAt) :=
    CandidateWiden68.words primitive 524288 s (Nat.le_refl _) input
  have frame : Frames [("candidate_vto_copy_27",524288)] s next.val :=
    write_frame (CandidateWiden68.frame primitive 524288 s)
  exact ⟨next.val, bind_trace ran CandidateWiden68.code_exact, data, frame⟩


attribute [local irreducible] CandidateWiden69.evaluate in
private theorem step69 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 362).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_28" 65536 (fun _ => LatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",65536)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := CandidateWiden69.evaluate primitive 65536 s
  have ran : Trace (M rest) bounds (CandidateWiden69.code 65536).surfaceBody s next.val :=
    ⟨next.property, CandidateWiden69.safe primitive 65536 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vto_copy_28" 65536 (fun _ => LatentDot70.latentWord) :=
    CandidateWiden69.words primitive 65536 s (Nat.le_refl _) input
  have frame : Frames [("candidate_vto_copy_28",65536)] s next.val :=
    write_frame (CandidateWiden69.frame primitive 65536 s)
  exact ⟨next.val, bind_trace ran CandidateWiden69.code_exact, data, frame⟩


private def Reads (rest : Algebra Word) (s : State Word) (source : List ComputeStmt)
    (port : RegionName) (width : Nat) (P : State Word → Prop) : Prop :=
  ∃ t, Trace (M rest) bounds source s t ∧ P t ∧ Frames [(port,width)] s t

private theorem bind {rest : Algebra Word} {code source : List ComputeStmt}
    {s : State Word} {r : RegionName} {size : Nat} {P : State Word → Prop}
    (known : Reads rest s code r size P) (sourceMatches : code = source) :
    Reads rest s source r size P := sourceMatches ▸ known


attribute [local irreducible] SecondStage71.evaluate in
private theorem step71_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp zero32))
    (input1 : MemoryAs s "candidate_vmm_5" 131072 (fun _ => fp scoreWord))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vadd_8") :
    Reads rest s (SecondStage71.code rows).surfaceBody "candidate_vadd_8" rows
      (fun t => MemoryAs t "candidate_vadd_8" rows (fun _ => fp scoreWord)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage71.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage71.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage71.safe primitive rows s bounds (by decide +kernel) (by decide +kernel)
      fit out⟩
  have words := SecondScoreReadback.stage71 primitive rows s fit input0 input1
  have frame := write_frame (SecondStage71.frame primitive rows s)
  exact ⟨next.val,ran,words,frame⟩

private theorem step71 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp zero32))
    (input1 : MemoryAs s "candidate_vmm_5" 131072 (fun _ => fp scoreWord)) :
    Reads rest s ((forward.drop 375).take 5) "candidate_vadd_8" 131072
      (fun t => MemoryAs t "candidate_vadd_8" 131072 (fun _ => fp scoreWord)) := by
  exact bind (step71_at rest s input0 input1 131072 (Nat.le_refl _) (by decide +kernel)) SecondStage71.code_exact
private theorem source_layout :
    (forward.drop 343).take 5 ++ ((forward.drop 348).take 5 ++ ((forward.drop 353).take 4 ++ ((forward.drop 357).take 5 ++ ((forward.drop 362).take 5 ++ ((forward.drop 367).take 8 ++ ((forward.drop 375).take 5)))))) =
    (forward.drop 343).take 37 := rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :

    ∃ t, Trace (M rest) bounds ((forward.drop 343).take 37) s t ∧
      MemoryAs t "candidate_vadd_8" 131072 (fun _ => fp scoreWord) := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨s65,ran65,words65,frame65⟩ := step65 rest s queryRotation
  obtain ⟨s66,ran66,words66,frame66⟩ := step66 rest s65 (keep frame65 (by decide) keyRotation)
  obtain ⟨s67,ran67,saved67,words67⟩ := RotaryDot67.execute primitive bounds s66
    (keep frame66 (by decide) words65) words66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame67 : Frames [("candidate_vbmm_2",131072)] s66 s67 := write_frame saved67
  obtain ⟨s68,ran68,words68,frame68⟩ := step68 rest s67
    (keep (frame65.append (frame66.append frame67)) (by decide) absorbedQuery)
  obtain ⟨s69,ran69,words69,frame69⟩ := step69 rest s68
    (keep (frame65.append (frame66.append (frame67.append frame68))) (by decide) keyLatent)
  obtain ⟨s70,ran70,words70,saved70⟩ := LatentDot70.execute primitive bounds s69
    (keep frame69 (by decide) words68) words69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame70 : Frames [("candidate_vmm_5",131072)] s69 s70 := write_frame saved70
  obtain ⟨s71,ran71,words71,frame71⟩ := step71 rest s70
    (keep (frame68.append (frame69.append frame70)) (by decide) words67) words70
  exact ⟨s71, bind_trace (ran65.concat (ran66.concat (ran67.concat (ran68.concat (ran69.concat (ran70.concat (ran71))))))) source_layout, words71⟩

#axiomsClean execute
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateUnscaledScores
