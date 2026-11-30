import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessCandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessLatentDot70
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessWiden68
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessWiden69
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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidateSecond

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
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


attribute [local irreducible] WitnessWiden68.evaluate in
private theorem step68_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (WitnessAbsorbedQuery.outputWord))
    (rows : Nat) (fit : rows ≤ 524288) (out : rows ≤ bounds "candidate_vto_copy_27") :
    ∃ t, Trace (M rest) bounds (WitnessWiden68.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_27" rows (WitnessLatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := WitnessWiden68.evaluate primitive rows s
  have ran : Trace (M rest) bounds (WitnessWiden68.code rows).surfaceBody s next.val :=
    ⟨next.property, WitnessWiden68.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, WitnessWiden68.words primitive rows s fit input, write_frame (WitnessWiden68.frame primitive rows s)⟩

private theorem step68 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vbmm" 1048576 (WitnessAbsorbedQuery.outputWord)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_27" 524288 (WitnessLatentDot70.queryWordAt) ∧ Frames [("candidate_vto_copy_27",524288)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step68_at rest s input 524288 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran WitnessWiden68.code_exact, data, frame⟩


attribute [local irreducible] WitnessWiden69.evaluate in
private theorem step69_at (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord))
    (rows : Nat) (fit : rows ≤ 65536) (out : rows ≤ bounds "candidate_vto_copy_28") :
    ∃ t, Trace (M rest) bounds (WitnessWiden69.code rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_28" rows (fun _ => WitnessLatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := WitnessWiden69.evaluate primitive rows s
  have ran : Trace (M rest) bounds (WitnessWiden69.code rows).surfaceBody s next.val :=
    ⟨next.property, WitnessWiden69.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, WitnessWiden69.words primitive rows s fit input, write_frame (WitnessWiden69.frame primitive rows s)⟩

private theorem step69 (rest : Algebra Word) (s : State Word) (input : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord)) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 362).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_28" 65536 (fun _ => WitnessLatentDot70.latentWord) ∧ Frames [("candidate_vto_copy_28",65536)] s t := by
  obtain ⟨next, ran, data, frame⟩ := step69_at rest s input 65536 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran WitnessWiden69.code_exact, data, frame⟩


attribute [local irreducible] SecondStage71.evaluate in
private theorem step71_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vadd_8") :
    ∃ t, Trace (M rest) bounds (SecondStage71.code rows).surfaceBody s t ∧ Frames [("candidate_vadd_8",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage71.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage71.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage71.safe primitive rows s bounds (by decide +kernel) (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage71.frame primitive rows s)⟩

private theorem step71 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 375).take 5) s t ∧ Frames [("candidate_vadd_8",131072)] s t := by
  obtain ⟨next, ran, frame⟩ := step71_at rest s 131072 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage71.code_exact, frame⟩


attribute [local irreducible] SecondStage72.evaluate in
private theorem step72_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vmul_20") :
    ∃ t, Trace (M rest) bounds (SecondStage72.code rows).surfaceBody s t ∧ Frames [("candidate_vmul_20",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage72.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage72.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage72.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage72.frame primitive rows s)⟩

private theorem step72 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 380).take 5) s t ∧ Frames [("candidate_vmul_20",131072)] s t := by
  obtain ⟨next, ran, frame⟩ := step72_at rest s 131072 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage72.code_exact, frame⟩


attribute [local irreducible] SecondStage73.evaluate in
private theorem step73_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 128) (out : rows ≤ bounds "candidate_vadd_9") :
    ∃ t, Trace (M rest) bounds (SecondStage73.code rows).surfaceBody s t ∧ Frames [("candidate_vadd_9",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage73.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage73.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage73.safe primitive rows s bounds fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage73.frame primitive rows s)⟩

private theorem step73 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 385).take 4) s t ∧ Frames [("candidate_vadd_9",128)] s t := by
  obtain ⟨next, ran, frame⟩ := step73_at rest s 128 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage73.code_exact, frame⟩


attribute [local irreducible] SecondStage74.evaluate in
private theorem step74_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 128) (out : rows ≤ bounds "candidate_vsub_3") :
    ∃ t, Trace (M rest) bounds (SecondStage74.code rows).surfaceBody s t ∧ Frames [("candidate_vsub_3",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage74.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage74.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage74.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage74.frame primitive rows s)⟩

private theorem step74 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 389).take 4) s t ∧ Frames [("candidate_vsub_3",128)] s t := by
  obtain ⟨next, ran, frame⟩ := step74_at rest s 128 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage74.code_exact, frame⟩


attribute [local irreducible] SecondStage75.evaluate in
private theorem step75_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (out : rows ≤ bounds "candidate_vgt_1") :
    ∃ t, Trace (M rest) bounds (SecondStage75.code rows).surfaceBody s t ∧ Frames [("candidate_vgt_1",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage75.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage75.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage75.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage75.frame primitive rows s)⟩

private theorem step75 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 393).take 4) s t ∧ Frames [("candidate_vgt_1",16384)] s t := by
  obtain ⟨next, ran, frame⟩ := step75_at rest s 16384 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage75.code_exact, frame⟩


attribute [local irreducible] SecondStage76.evaluate in
private theorem step76_at (rest : Algebra Word) (s : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vmasked_fill_3") :
    ∃ t, Trace (M rest) bounds (SecondStage76.code rows).surfaceBody s t ∧ Frames [("candidate_vmasked_fill_3",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage76.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage76.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage76.safe primitive rows s bounds (by decide +kernel) (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage76.frame primitive rows s)⟩

private theorem step76 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 397).take 5) s t ∧ Frames [("candidate_vmasked_fill_3",131072)] s t := by
  obtain ⟨next, ran, frame⟩ := step76_at rest s 131072 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage76.code_exact, frame⟩


attribute [local irreducible] SecondStage77.evaluate in
private theorem step77_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vsoftmax_1") :
    ∃ t, Trace (M rest) bounds (SecondStage77.code rows).surfaceBody s t ∧ Frames [("candidate_vsoftmax_1",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage77.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage77.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage77.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage77.frame primitive rows s)⟩

private theorem step77 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 402).take 11) s t ∧
      Frames [("candidate_vsoftmax_1",131072)] s t := by
  obtain ⟨next, ran, frame⟩ := step77_at rest s 131072 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage77.code_exact, frame⟩

attribute [local irreducible] SecondStage78.evaluate in
private theorem step78_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (out : rows ≤ bounds "candidate_vto_copy_29") :
    ∃ t, Trace (M rest) bounds (SecondStage78.code rows).surfaceBody s t ∧ Frames [("candidate_vto_copy_29",rows)] s t := by
  let primitive := witnessRest (withKeyWidth rest)
  let next := SecondStage78.evaluate primitive rows s
  have ran : Trace (M rest) bounds (SecondStage78.code rows).surfaceBody s next.val :=
    ⟨next.property, SecondStage78.safe primitive rows s bounds (by decide +kernel) fit out⟩
  exact ⟨next.val, ran, write_frame (SecondStage78.frame primitive rows s)⟩

private theorem step78 (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 413).take 5) s t ∧
      Frames [("candidate_vto_copy_29",131072)] s t := by
  obtain ⟨next, ran, frame⟩ := step78_at rest s 131072 (Nat.le_refl _) (by decide +kernel)
  exact ⟨next, bind_trace ran SecondStage78.code_exact, frame⟩


def writes : List (RegionName × Nat) :=
  [("candidate_vto_copy_25",65536), ("candidate_vto_copy_26",8192), ("candidate_vbmm_2",131072), ("candidate_vto_copy_27",524288), ("candidate_vto_copy_28",65536), ("candidate_vmm_5",131072), ("candidate_vadd_8",131072), ("candidate_vmul_20",131072), ("candidate_vadd_9",128), ("candidate_vsub_3",128), ("candidate_vgt_1",16384), ("candidate_vmasked_fill_3",131072), ("candidate_vsoftmax_1",131072), ("candidate_vto_copy_29",131072), ("candidate_vmm_6",524288)]

private theorem adjacent (body : List ComputeStmt) (offset first next middle total : Nat)
    (nextOffset : offset + first = middle) (totalCount : first + next = total) :
    (body.drop offset).take first ++ (body.drop middle).take next =
      (body.drop offset).take total := by
  rw [← nextOffset, ← totalCount]
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] local_mla_fa4_absorb_fwd.Kernels.candidate ComputeKernel.surfaceBody in
private theorem source :
    ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 343).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 348).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 353).take 4) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 362).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 367).take 8) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 375).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 380).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 385).take 4) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 389).take 4) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 393).take 4) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 397).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 402).take 11) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 413).take 5) ++
      (((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 418).take 8))))))))))))))) =
    ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 343).take 83) := by
  rw [adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 413 5 8 418 13 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 402 11 13 413 24 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 397 5 24 402 29 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 393 4 29 397 33 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 389 4 33 393 37 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 385 4 37 389 41 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 380 5 41 385 46 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 375 5 46 380 51 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 367 8 51 375 59 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 362 5 59 367 64 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 357 5 64 362 69 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 353 4 69 357 73 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 348 5 73 353 78 rfl rfl,
    adjacent local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody 343 5 78 348 83 rfl rfl]

theorem execute (rest : Algebra Word) (s : State Word)
    (data : WitnessCandidatePrepared.Prepared s) :
    ∃ t, Trace (M rest) bounds ((local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 343).take 83) s t ∧ Frames writes s t := by
  let primitive := witnessRest (withKeyWidth rest)
  obtain ⟨s65,ran65,words65,frame65⟩ := step65 rest s data.queryRotation
  obtain ⟨s66,ran66,words66,frame66⟩ := step66 rest s65 (keep frame65 (by decide) data.keyRotation)
  obtain ⟨s67,ran67,saved67,_⟩ := RotaryDot67.execute primitive bounds s66
    (keep frame66 (by decide) words65) words66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame67 : Frames [("candidate_vbmm_2",131072)] s66 s67 := write_frame saved67
  obtain ⟨s68,ran68,words68,frame68⟩ := step68 rest s67
    (keep (frame65.append (frame66.append frame67)) (by decide) data.absorbedQuery)
  obtain ⟨s69,ran69,words69,frame69⟩ := step69 rest s68
    (keep (frame65.append (frame66.append (frame67.append frame68))) (by decide) data.keyLatent)
  obtain ⟨s70,ran70,_,saved70⟩ := WitnessLatentDot70.execute primitive bounds s69
    (keep frame69 (by decide) words68) words69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame70 : Frames [("candidate_vmm_5",131072)] s69 s70 := write_frame saved70
  obtain ⟨s71,ran71,frame71⟩ := step71 rest s70
  obtain ⟨s72,ran72,frame72⟩ := step72 rest s71
  obtain ⟨s73,ran73,frame73⟩ := step73 rest s72
  obtain ⟨s74,ran74,frame74⟩ := step74 rest s73
  obtain ⟨s75,ran75,frame75⟩ := step75 rest s74
  obtain ⟨s76,ran76,frame76⟩ := step76 rest s75
  obtain ⟨s77,ran77,frame77⟩ := step77 rest s76
  obtain ⟨s78,ran78,frame78⟩ := step78 rest s77
  obtain ⟨s79,ran79,saved79⟩ := ValueDot79.execute primitive bounds s78
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have frame79 : Frames [("candidate_vmm_6",524288)] s78 s79 := write_frame saved79
  exact ⟨s79, bind_trace (ran65.concat (ran66.concat (ran67.concat (ran68.concat (ran69.concat (ran70.concat (ran71.concat (ran72.concat (ran73.concat (ran74.concat (ran75.concat (ran76.concat (ran77.concat (ran78.concat ran79)))))))))))))) source,
    (frame65.append (frame66.append (frame67.append (frame68.append (frame69.append (frame70.append (frame71.append (frame72.append (frame73.append (frame74.append (frame75.append (frame76.append (frame77.append (frame78.append frame79))))))))))))))⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidateSecond
