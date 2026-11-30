import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden50
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden51
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden53
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden54
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot55
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot52
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreAddition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage57
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage58
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage59
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage60
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage61
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage62
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage63

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardFirstScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open ProjectionPrelude (bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 25000000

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
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 260).take 5) "candidate_vto_copy_20" 65536 (fun t => MemoryAs t "candidate_vto_copy_20" 65536 (fun _ => fp zero32)) := by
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
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 265).take 5) "candidate_vto_copy_21" 8192 (fun t => MemoryAs t "candidate_vto_copy_21" 8192 (fun _ => fp zero32)) := by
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
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 274).take 5) "candidate_vto_copy_22" 524288 (fun t => MemoryAs t "candidate_vto_copy_22" 524288 (LatentDot55.queryWordAt)) := by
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
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 279).take 5) "candidate_vto_copy_23" 65536 (fun t => MemoryAs t "candidate_vto_copy_23" 65536 (fun _ => LatentDot55.latentWord)) := by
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
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 292).take 5) "candidate_vadd_6" 131072 (fun t => MemoryAs t "candidate_vadd_6" 131072 (fun _ => fp scoreWord)) := by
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


attribute [local irreducible] ScoreStage57.evaluate in
private theorem step57 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_6" 131072 (fun _ => fp scoreWord)) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 297).take 5) "candidate_vmul_19" 131072 (fun t => MemoryAs t "candidate_vmul_19" 131072 (fun _ => fp scaledScore)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage57.evaluate primitive 131072 s
  have ran : Trace (M rest) bounds (ScoreStage57.code 131072).surfaceBody s next.val :=
    ⟨next.property, ScoreStage57.safe primitive 131072 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vmul_19" 131072 (fun _ => fp scaledScore) :=
    ScoreStage57.words primitive 131072 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vmul_19",131072)] s next.val :=
    write_frame (ScoreStage57.frame primitive 131072 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreStage57.code_exact


attribute [local irreducible] ScoreStage58.evaluate in
private theorem step58 (rest : Algebra Word) (s : State Word)
     :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 302).take 4) "candidate_vadd_7" 128 (fun t => MemoryAs t "candidate_vadd_7" 128 (fun a => signed ((a : Int) + 128))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage58.evaluate primitive 128 s
  have ran : Trace (M rest) bounds (ScoreStage58.code 128).surfaceBody s next.val :=
    ⟨next.property, ScoreStage58.safe primitive 128 s bounds 
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vadd_7" 128 (fun a => signed ((a : Int) + 128)) :=
    ScoreStage58.words primitive 128 s (Nat.le_refl _)
  have frame : Frames [("candidate_vadd_7",128)] s next.val :=
    write_frame (ScoreStage58.frame primitive 128 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreStage58.code_exact


attribute [local irreducible] ScoreStage59.evaluate in
private theorem step59 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_7" 128 (fun a => signed ((a : Int) + 128))) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 306).take 4) "candidate_vsub_2" 128 (fun t => MemoryAs t "candidate_vsub_2" 128 (fun a => signed (a : Int))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage59.evaluate primitive 128 s
  have ran : Trace (M rest) bounds (ScoreStage59.code 128).surfaceBody s next.val :=
    ⟨next.property, ScoreStage59.safe primitive 128 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vsub_2" 128 (fun a => signed (a : Int)) :=
    ScoreStage59.words primitive 128 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vsub_2",128)] s next.val :=
    write_frame (ScoreStage59.frame primitive 128 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreStage59.code_exact


attribute [local irreducible] ScoreStage60.evaluate in
private theorem step60 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsub_2" 128 (fun a => signed (a : Int))) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 310).take 4) "candidate_vgt" 16384 (fun t => MemoryAs t "candidate_vgt" 16384 (fun a => predicate (causalOff a))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage60.evaluate primitive 16384 s
  have ran : Trace (M rest) bounds (ScoreStage60.code 16384).surfaceBody s next.val :=
    ⟨next.property, ScoreStage60.safe primitive 16384 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vgt" 16384 (fun a => predicate (causalOff a)) :=
    ScoreStage60.words primitive 16384 s (Nat.le_refl _) input0
  have frame : Frames [("candidate_vgt",16384)] s next.val :=
    write_frame (ScoreStage60.frame primitive 16384 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreStage60.code_exact


attribute [local irreducible] ScoreStage61.evaluate in
private theorem step61 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun a => predicate (causalOff a))) (input1 : MemoryAs s "candidate_vmul_19" 131072 (fun _ => fp scaledScore)) :
    Reads rest s ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 314).take 5) "candidate_vmasked_fill_2" 131072 (fun t => MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage61.evaluate primitive 131072 s
  have ran : Trace (M rest) bounds (ScoreStage61.code 131072).surfaceBody s next.val :=
    ⟨next.property, ScoreStage61.safe primitive 131072 s bounds (by decide +kernel) (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have data : MemoryAs next.val "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)) :=
    ScoreStage61.words primitive 131072 s (Nat.le_refl _) input0 input1
  have frame : Frames [("candidate_vmasked_fill_2",131072)] s next.val :=
    write_frame (ScoreStage61.frame primitive 131072 s)
  exact bind ⟨next.val,ran,data,frame⟩ ScoreStage61.code_exact



private abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem stem_layout :
    ((body.drop 260).take 5) ++ (((body.drop 265).take 5) ++ (((body.drop 270).take 4) ++ (((body.drop 274).take 5) ++ (((body.drop 279).take 5) ++ (((body.drop 284).take 8)))))) =
      (body.drop 260).take 32 := rfl

theorem stem (rest : Algebra Word) (s : State Word) (data : CandidateRotaryAndAbsorption.Prepared s) :
    ∃ t, Trace (M rest) bounds ((body.drop 260).take 32) s t ∧
      MemoryAs t "candidate_vbmm_1" 131072 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vmm_3" 131072 (fun _ => fp scoreWord) := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨s50, ran50, words50, frame50⟩ := step50 rest s data.queryRotation
  obtain ⟨s51, ran51, words51, frame51⟩ := step51 rest s50 (keep frame50 (by decide) data.keyRotation)
  obtain ⟨s52, ran52, saved52, words52⟩ := RotaryDot52.execute primitive bounds s51
    (keep frame51 (by decide) words50) words51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame52 : Frames [("candidate_vbmm_1",131072)] s51 s52 := write_frame saved52
  obtain ⟨s53, ran53, words53, frame53⟩ := step53 rest s52 (keep (frame50.append (frame51.append frame52)) (by decide) data.absorbedQuery)
  obtain ⟨s54, ran54, words54, frame54⟩ := step54 rest s53 (keep (frame50.append (frame51.append (frame52.append frame53))) (by decide) data.keyLatent)
  obtain ⟨s55, ran55, words55, saved55⟩ := LatentDot55.execute primitive bounds s54
    (keep frame54 (by decide) words53) words54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s55, bind_trace (ran50.concat (ran51.concat (ran52.concat (ran53.concat (ran54.concat (ran55)))))) stem_layout,
    fun i live => (saved55 "candidate_vbmm_1" i (Or.inl (by decide))).trans
      (keep (frame53.append frame54) (by decide) words52 i live), words55⟩

private theorem mask_layout :
    ((body.drop 292).take 5) ++ (((body.drop 297).take 5) ++ (((body.drop 302).take 4) ++ (((body.drop 306).take 4) ++ (((body.drop 310).take 4) ++ (((body.drop 314).take 5)))))) =
      (body.drop 292).take 27 := rfl

theorem mask (rest : Algebra Word) (s : State Word)
    (rotary : MemoryAs s "candidate_vbmm_1" 131072 (fun _ => fp zero32))
    (content : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (M rest) bounds ((body.drop 292).take 27) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)) := by
  obtain ⟨s56, ran56, words56, _⟩ := step56 rest s rotary content
  obtain ⟨s57, ran57, words57, _⟩ := step57 rest s56 words56
  obtain ⟨s58, ran58, words58, frame58⟩ := step58 rest s57
  obtain ⟨s59, ran59, words59, frame59⟩ := step59 rest s58 words58
  obtain ⟨s60, ran60, words60, frame60⟩ := step60 rest s59 words59
  obtain ⟨s61, ran61, words61, _⟩ := step61 rest s60 words60
    (keep (frame58.append (frame59.append frame60)) (by decide) words57)
  exact ⟨s61, bind_trace (ran56.concat (ran57.concat (ran58.concat (ran59.concat (ran60.concat (ran61)))))) mask_layout, words61⟩

#axiomsClean stem
#axiomsClean mask

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardFirstScores
