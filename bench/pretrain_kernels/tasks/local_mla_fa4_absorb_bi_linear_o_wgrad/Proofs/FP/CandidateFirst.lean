import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SoftmaxReadback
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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateFirst

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open CandidatePreparation (forward Prepared)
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


attribute [local irreducible] ScoreStage57.evaluate in
private theorem step57 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_6" 131072 (fun _ => fp scoreWord)) :
    Reads rest s ((forward.drop 297).take 5) "candidate_vmul_19" 131072 (fun t => MemoryAs t "candidate_vmul_19" 131072 (fun _ => fp scaledScore)) := by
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
    Reads rest s ((forward.drop 302).take 4) "candidate_vadd_7" 128 (fun t => MemoryAs t "candidate_vadd_7" 128 (fun a => signed ((a : Int) + 128))) := by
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
    Reads rest s ((forward.drop 306).take 4) "candidate_vsub_2" 128 (fun t => MemoryAs t "candidate_vsub_2" 128 (fun a => signed (a : Int))) := by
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
    Reads rest s ((forward.drop 310).take 4) "candidate_vgt" 16384 (fun t => MemoryAs t "candidate_vgt" 16384 (fun a => predicate (causalOff a))) := by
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
    Reads rest s ((forward.drop 314).take 5) "candidate_vmasked_fill_2" 131072 (fun t => MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a))) := by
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


attribute [local irreducible] ScoreStage62.evaluate in
private theorem step62_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a)))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vsoftmax") :
    Reads rest s (ScoreStage62.code rows).surfaceBody "candidate_vsoftmax" rows (fun t => MemoryAs t "candidate_vsoftmax" rows (fun i => fp
      (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage62.evaluate primitive rows s
  have ran : Trace (M rest) bounds (ScoreStage62.code rows).surfaceBody s next.val :=
    ⟨next.property, ScoreStage62.safe primitive rows s bounds (by decide +kernel)
      fit out⟩
  have data := SoftmaxReadback.first_words (withKeyWidth rest) rows s input0
  have frame : Frames [("candidate_vsoftmax",rows)] s next.val :=
    write_frame (ScoreStage62.frame primitive rows s)
  exact ⟨next.val,ran,data,frame⟩

private theorem step62 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a => fp (newCausalWord a))) :
    Reads rest s ((forward.drop 319).take 11) "candidate_vsoftmax" 131072 (fun t => MemoryAs t "candidate_vsoftmax" 131072 (fun i => fp
      (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) := by
  exact bind (step62_at rest s input0 131072 (Nat.le_refl _) (by decide +kernel)) ScoreStage62.code_exact


attribute [local irreducible] ScoreStage63.evaluate in
private theorem step63_at (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vsoftmax" 131072 (fun i => fp
      (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i))))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vto_copy_24") :
    Reads rest s (ScoreStage63.code rows).surfaceBody "candidate_vto_copy_24" rows (fun t => MemoryAs t "candidate_vto_copy_24" rows SoftmaxReadback.narrowed) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := ScoreStage63.evaluate primitive rows s
  have ran : Trace (M rest) bounds (ScoreStage63.code rows).surfaceBody s next.val :=
    ⟨next.property, ScoreStage63.safe primitive rows s bounds (by decide +kernel)
      fit out⟩
  have data := SoftmaxReadback.first_narrowed primitive rows s fit input
  have frame : Frames [("candidate_vto_copy_24",rows)] s next.val :=
    write_frame (ScoreStage63.frame primitive rows s)
  exact ⟨next.val,ran,data,frame⟩

private theorem step63 (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vsoftmax" 131072 (fun i => fp
      (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) :
    Reads rest s ((forward.drop 330).take 5) "candidate_vto_copy_24" 131072 (fun t => MemoryAs t "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed) := by
  exact bind (step63_at rest s input 131072 (Nat.le_refl _) (by decide +kernel)) ScoreStage63.code_exact


def scoreWrites : List (RegionName × Nat) :=
  [("candidate_vto_copy_20",65536), ("candidate_vto_copy_21",8192), ("candidate_vbmm_1",131072), ("candidate_vto_copy_22",524288), ("candidate_vto_copy_23",65536), ("candidate_vmm_3",131072), ("candidate_vadd_6",131072), ("candidate_vmul_19",131072), ("candidate_vadd_7",128), ("candidate_vsub_2",128), ("candidate_vgt",16384), ("candidate_vmasked_fill_2",131072)]

def writes : List (RegionName × Nat) :=
  scoreWrites ++ ([("candidate_vsoftmax",131072), ("candidate_vto_copy_24",131072)] : List (RegionName × Nat))

private theorem adjacent (body : List ComputeStmt) (offset first next middle total : Nat)
    (nextOffset : offset + first = middle) (totalCount : first + next = total) :
    (body.drop offset).take first ++ (body.drop middle).take next =
      (body.drop offset).take total := by
  rw [← nextOffset, ← totalCount]
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] Kernels.candidate ComputeKernel.surfaceBody in
private theorem score_source :
    ((forward.drop 260).take 5) ++
      (((forward.drop 265).take 5) ++
      (((forward.drop 270).take 4) ++
      (((forward.drop 274).take 5) ++
      (((forward.drop 279).take 5) ++
      (((forward.drop 284).take 8) ++
      (((forward.drop 292).take 5) ++
      (((forward.drop 297).take 5) ++
      (((forward.drop 302).take 4) ++
      (((forward.drop 306).take 4) ++
      (((forward.drop 310).take 4) ++
      (((forward.drop 314).take 5)))))))))))) =
    ((forward.drop 260).take 59) := by
  rw [adjacent forward 310 4 5 314 9 rfl rfl,
    adjacent forward 306 4 9 310 13 rfl rfl,
    adjacent forward 302 4 13 306 17 rfl rfl,
    adjacent forward 297 5 17 302 22 rfl rfl,
    adjacent forward 292 5 22 297 27 rfl rfl,
    adjacent forward 284 8 27 292 35 rfl rfl,
    adjacent forward 279 5 35 284 40 rfl rfl,
    adjacent forward 274 5 40 279 45 rfl rfl,
    adjacent forward 270 4 45 274 49 rfl rfl,
    adjacent forward 265 5 49 270 54 rfl rfl,
    adjacent forward 260 5 54 265 59 rfl rfl]

private theorem finish_source :
    (forward.drop 260).take 59 ++ (((forward.drop 319).take 11) ++
      ((forward.drop 330).take 5)) = (forward.drop 260).take 75 := rfl

theorem masked (rest : Algebra Word) (s : State Word)
    (queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 260).take 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) ∧ Frames scoreWrites s t := by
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
  obtain ⟨s57, ran57, words57, frame57⟩ := step57 rest s56 words56
  obtain ⟨s58, ran58, words58, frame58⟩ := step58 rest s57
  obtain ⟨s59, ran59, words59, frame59⟩ := step59 rest s58 words58
  obtain ⟨s60, ran60, words60, frame60⟩ := step60 rest s59 words59
  obtain ⟨s61, ran61, words61, frame61⟩ := step61 rest s60 words60 (keep (frame58.append (frame59.append frame60)) (by decide) words57)
  exact ⟨s61, bind_trace (ran50.concat (ran51.concat (ran52.concat (ran53.concat (ran54.concat (ran55.concat (ran56.concat (ran57.concat (ran58.concat (ran59.concat (ran60.concat (ran61)))))))))))) score_source, words61, frame50.append (frame51.append (frame52.append (frame53.append (frame54.append (frame55.append (frame56.append (frame57.append (frame58.append (frame59.append (frame60.append (frame61)))))))))))⟩

theorem execute (rest : Algebra Word) (s : State Word) (data : Prepared s) :
    ∃ t, Trace (M rest) bounds ((forward.drop 260).take 75) s t ∧
      MemoryAs t "candidate_vto_copy_24" 131072 SoftmaxReadback.narrowed ∧ Frames writes s t := by
  obtain ⟨a, scored, scores, frame⟩ := masked rest s
    data.queryRotation data.keyRotation data.absorbedQuery data.keyLatent
  obtain ⟨b, normalized, probabilities, normFrame⟩ := step62 rest a scores
  obtain ⟨t, narrowed, weights, castFrame⟩ := step63 rest b probabilities
  exact ⟨t, bind_trace (scored.concat (normalized.concat narrowed)) finish_source, weights,
    frame.append (normFrame.append castFrame)⟩

#axiomsClean masked
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateFirst
