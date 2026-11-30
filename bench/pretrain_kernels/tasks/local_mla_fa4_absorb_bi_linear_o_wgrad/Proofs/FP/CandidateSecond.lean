import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SecondScoreReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueReadback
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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateSecond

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
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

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

attribute [local irreducible] SecondStage72.evaluate in
private theorem step72_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_8" 131072 (fun _ => fp scoreWord))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vmul_20") :
    Reads rest s (SecondStage72.code rows).surfaceBody "candidate_vmul_20" rows
      (fun t => MemoryAs t "candidate_vmul_20" rows (fun _ => fp scaledScore)) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage72.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage72.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage72.safe primitive rows s bounds (by decide +kernel)
      fit out⟩
  have words := SecondScoreReadback.stage72 primitive rows s fit input0
  have frame := write_frame (SecondStage72.frame primitive rows s)
  exact ⟨next.val,ran,words,frame⟩

private theorem step72 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_8" 131072 (fun _ => fp scoreWord)) :
    Reads rest s ((forward.drop 380).take 5) "candidate_vmul_20" 131072
      (fun t => MemoryAs t "candidate_vmul_20" 131072 (fun _ => fp scaledScore)) := by
  exact bind (step72_at rest s input0 131072 (Nat.le_refl _) (by decide +kernel)) SecondStage72.code_exact

attribute [local irreducible] SecondStage73.evaluate in
private theorem step73 (rest : Algebra Word) (s : State Word) :
    Reads rest s ((forward.drop 385).take 4) "candidate_vadd_9" 128
      (fun t => MemoryAs t "candidate_vadd_9" 128 (fun i => signed ((i : Int) + 128))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage73.evaluate primitive 128 s
  have ran : Trace (M rest) bounds (SecondStage73.code 128).surfaceBody s next.val :=
    ⟨next.property, SecondStage73.safe primitive 128 s bounds
      (Nat.le_refl _) (by decide +kernel)⟩
  have words := SecondScoreReadback.stage73 primitive 128 s (Nat.le_refl _)
  have frame := write_frame (SecondStage73.frame primitive 128 s)
  exact bind ⟨next.val,ran,words,frame⟩ SecondStage73.code_exact

attribute [local irreducible] SecondStage74.evaluate in
private theorem step74 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_9" 128 (fun i => signed ((i : Int) + 128))) :
    Reads rest s ((forward.drop 389).take 4) "candidate_vsub_3" 128
      (fun t => MemoryAs t "candidate_vsub_3" 128 (fun i => signed (i : Int))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage74.evaluate primitive 128 s
  have ran : Trace (M rest) bounds (SecondStage74.code 128).surfaceBody s next.val :=
    ⟨next.property, SecondStage74.safe primitive 128 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have words := SecondScoreReadback.stage74 primitive 128 s (Nat.le_refl _) input0
  have frame := write_frame (SecondStage74.frame primitive 128 s)
  exact bind ⟨next.val,ran,words,frame⟩ SecondStage74.code_exact

attribute [local irreducible] SecondStage75.evaluate in
private theorem step75 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsub_3" 128 (fun i => signed (i : Int))) :
    Reads rest s ((forward.drop 393).take 4) "candidate_vgt_1" 16384
      (fun t => MemoryAs t "candidate_vgt_1" 16384 (fun i => predicate (causalOff i))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage75.evaluate primitive 16384 s
  have ran : Trace (M rest) bounds (SecondStage75.code 16384).surfaceBody s next.val :=
    ⟨next.property, SecondStage75.safe primitive 16384 s bounds (by decide +kernel)
      (Nat.le_refl _) (by decide +kernel)⟩
  have words := SecondScoreReadback.stage75 primitive 16384 s (Nat.le_refl _) input0
  have frame := write_frame (SecondStage75.frame primitive 16384 s)
  exact bind ⟨next.val,ran,words,frame⟩ SecondStage75.code_exact

attribute [local irreducible] SecondStage76.evaluate in
private theorem step76_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt_1" 16384 (fun i => predicate (causalOff i)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun _ => fp scaledScore))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vmasked_fill_3") :
    Reads rest s (SecondStage76.code rows).surfaceBody "candidate_vmasked_fill_3" rows
      (fun t => MemoryAs t "candidate_vmasked_fill_3" rows (fun i => fp (newCausalWord i))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage76.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage76.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage76.safe primitive rows s bounds (by decide +kernel) (by decide +kernel)
      fit out⟩
  have words := SecondScoreReadback.stage76 primitive rows s fit input0 input1
  have frame := write_frame (SecondStage76.frame primitive rows s)
  exact ⟨next.val,ran,words,frame⟩

private theorem step76 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt_1" 16384 (fun i => predicate (causalOff i)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun _ => fp scaledScore)) :
    Reads rest s ((forward.drop 397).take 5) "candidate_vmasked_fill_3" 131072
      (fun t => MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i))) := by
  exact bind (step76_at rest s input0 input1 131072 (Nat.le_refl _) (by decide +kernel)) SecondStage76.code_exact

attribute [local irreducible] SecondStage77.evaluate in
private theorem step77_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vsoftmax_1") :
    Reads rest s (SecondStage77.code rows).surfaceBody "candidate_vsoftmax_1" rows
      (fun t => MemoryAs t "candidate_vsoftmax_1" rows (fun i => fp (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage77.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage77.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage77.safe primitive rows s bounds (by decide +kernel)
      fit out⟩
  have words := SoftmaxReadback.second_words (withKeyWidth rest) rows s input0
  have frame := write_frame (SecondStage77.frame primitive rows s)
  exact ⟨next.val,ran,words,frame⟩

private theorem step77 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i))) :
    Reads rest s ((forward.drop 402).take 11) "candidate_vsoftmax_1" 131072
      (fun t => MemoryAs t "candidate_vsoftmax_1" 131072 (fun i => fp (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) := by
  exact bind (step77_at rest s input0 131072 (Nat.le_refl _) (by decide +kernel)) SecondStage77.code_exact

attribute [local irreducible] SecondStage78.evaluate in
private theorem step78_at (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsoftmax_1" 131072 (fun i => fp (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i))))
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vto_copy_29") :
    Reads rest s (SecondStage78.code rows).surfaceBody "candidate_vto_copy_29" rows
      (fun t => MemoryAs t "candidate_vto_copy_29" rows SoftmaxReadback.narrowed) := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage78.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage78.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage78.safe primitive rows s bounds (by decide +kernel)
      fit out⟩
  have words := SoftmaxReadback.second_narrowed primitive rows s fit input0
  have frame := write_frame (SecondStage78.frame primitive rows s)
  exact ⟨next.val,ran,words,frame⟩

private theorem step78 (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsoftmax_1" 131072 (fun i => fp (CausalProbability.probability (SoftmaxReadback.query i) (SoftmaxReadback.key i)))) :
    Reads rest s ((forward.drop 413).take 5) "candidate_vto_copy_29" 131072
      (fun t => MemoryAs t "candidate_vto_copy_29" 131072 SoftmaxReadback.narrowed) := by
  exact bind (step78_at rest s input0 131072 (Nat.le_refl _) (by decide +kernel)) SecondStage78.code_exact

def scoreWrites : List (RegionName × Nat) :=
  [("candidate_vto_copy_25",65536), ("candidate_vto_copy_26",8192), ("candidate_vbmm_2",131072), ("candidate_vto_copy_27",524288), ("candidate_vto_copy_28",65536), ("candidate_vmm_5",131072), ("candidate_vadd_8",131072), ("candidate_vmul_20",131072), ("candidate_vadd_9",128), ("candidate_vsub_3",128), ("candidate_vgt_1",16384), ("candidate_vmasked_fill_3",131072)]

def writes : List (RegionName × Nat) :=
  scoreWrites ++ ([("candidate_vsoftmax_1",131072), ("candidate_vto_copy_29",131072), ("candidate_vmm_6",524288)] : List (RegionName × Nat))

private theorem adjacent (body : List ComputeStmt) (offset first next middle total : Nat)
    (nextOffset : offset + first = middle) (totalCount : first + next = total) :
    (body.drop offset).take first ++ (body.drop middle).take next =
      (body.drop offset).take total := by
  rw [← nextOffset, ← totalCount]
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] Kernels.candidate ComputeKernel.surfaceBody in
private theorem score_source :
    ((forward.drop 343).take 5) ++
      (((forward.drop 348).take 5) ++
      (((forward.drop 353).take 4) ++
      (((forward.drop 357).take 5) ++
      (((forward.drop 362).take 5) ++
      (((forward.drop 367).take 8) ++
      (((forward.drop 375).take 5) ++
      (((forward.drop 380).take 5) ++
      (((forward.drop 385).take 4) ++
      (((forward.drop 389).take 4) ++
      (((forward.drop 393).take 4) ++
      (((forward.drop 397).take 5)))))))))))) =
    ((forward.drop 343).take 59) := by
  rw [adjacent forward 393 4 5 397 9 rfl rfl,
    adjacent forward 389 4 9 393 13 rfl rfl,
    adjacent forward 385 4 13 389 17 rfl rfl,
    adjacent forward 380 5 17 385 22 rfl rfl,
    adjacent forward 375 5 22 380 27 rfl rfl,
    adjacent forward 367 8 27 375 35 rfl rfl,
    adjacent forward 362 5 35 367 40 rfl rfl,
    adjacent forward 357 5 40 362 45 rfl rfl,
    adjacent forward 353 4 45 357 49 rfl rfl,
    adjacent forward 348 5 49 353 54 rfl rfl,
    adjacent forward 343 5 54 348 59 rfl rfl]

private theorem finish_source :
    (forward.drop 343).take 59 ++ (((forward.drop 402).take 11) ++
      (((forward.drop 413).take 5) ++ ((forward.drop 418).take 8))) =
      (forward.drop 343).take 83 := rfl

theorem masked (rest : Algebra Word) (s : State Word)
    (queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((forward.drop 343).take 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧ Frames scoreWrites s t := by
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
  obtain ⟨s72,ran72,words72,frame72⟩ := step72 rest s71 words71
  obtain ⟨s73,ran73,words73,frame73⟩ := step73 rest s72
  obtain ⟨s74,ran74,words74,frame74⟩ := step74 rest s73 words73
  obtain ⟨s75,ran75,words75,frame75⟩ := step75 rest s74 words74
  obtain ⟨s76,ran76,words76,frame76⟩ := step76 rest s75 words75
    (keep (frame73.append (frame74.append frame75)) (by decide) words72)
  exact ⟨s76, bind_trace (ran65.concat (ran66.concat (ran67.concat (ran68.concat (ran69.concat (ran70.concat (ran71.concat (ran72.concat (ran73.concat (ran74.concat (ran75.concat (ran76)))))))))))) score_source, words76, frame65.append (frame66.append (frame67.append (frame68.append (frame69.append (frame70.append (frame71.append (frame72.append (frame73.append (frame74.append (frame75.append (frame76)))))))))))⟩

theorem execute (rest : Algebra Word) (s : State Word) (data : Prepared s) :
    ∃ t, Trace (M rest) bounds ((forward.drop 343).take 83) s t ∧
      ValueReadback.ZeroProducts t "candidate_vmm_6" 524288 ∧ Frames writes s t := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨a, scored, scores, frame⟩ := masked rest s
    data.queryRotation data.keyRotation data.absorbedQuery data.keyLatent
  obtain ⟨b, normalized, probabilities, normFrame⟩ := step77 rest a scores
  obtain ⟨c, narrowed, weights, castFrame⟩ := step78 rest b probabilities
  let prefixFrame := frame.append (normFrame.append castFrame)
  obtain ⟨t, valueRun, values, saved⟩ := ValueReadback.execute_second primitive bounds c weights
    (keep prefixFrame (by decide +kernel) data.keyLatent)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, bind_trace (scored.concat (normalized.concat (narrowed.concat valueRun))) finish_source,
    values, frame.append (normFrame.append (castFrame.append (write_frame saved)))⟩

#axiomsClean masked
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateSecond
