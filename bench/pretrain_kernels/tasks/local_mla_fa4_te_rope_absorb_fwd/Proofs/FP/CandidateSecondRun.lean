import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateSecondWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateSecondAttentionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.RotaryDot67
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden68
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateWiden69
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.LatentDot70
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage71
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage72
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage73
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage74
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage75
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage76
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage77
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.SecondStage78

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSecondRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open BufferBounds (bounds)
open CandidateSecondAttentionBinding (names)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 24000000

private abbrev limits := sourceBounds names bounds
private abbrev canonical := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev source := Kernels.candidate.surfaceBody

private theorem bind {M : Algebra Word} {b : RegionName → Nat} {s t : State Word} {a c : List ComputeStmt}
    (ran : Trace M b a s t) (same : a = c) : Trace M b c s t := same ▸ ran

private theorem adjacent (code : List ComputeStmt) (offset first next : Nat) :
    (code.drop offset).take first ++ (code.drop (offset + first)).take next =
     (code.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := code.drop offset) (i := first) (j := next)).symm

section
open RotaryDot67

attribute [local irreducible] prepareCandidate55 workCandidate55 in
private theorem rotary (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((canonical.drop 353).take 4) s t := by
  let p := prepareCandidate55 M 8192 16384 128 128 s
  have started : Trace (model M) limits (startCandidate55 8192 16384 128 128) s p.val :=
    ⟨p.property, safePrepareCandidate55 M 8192 16384 128 128 s limits⟩
  have advance (g : Nat) (z : State Word) (inside : g < 8) (axes : AxesCandidate55 128 128 z) :
      ∃ t, Trace (model M) limits (bodyCandidate55 8192 16384 128 128)
        (z.setReg "r67_group" .nat [] (fun _ => g)) t ∧ AxesCandidate55 128 128 t := by
    let t := workCandidate55 M 8192 16384 128 128 z g axes
    exact ⟨t.val, ⟨t.property, safeWorkCandidate55 M 8192 16384 128 128 z g axes limits
      (by decide) (by decide) inside (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rfl⟩, stableAxesCandidate55 M 8192 16384 128 128 z g axes⟩
  obtain ⟨t, loop, _⟩ := indexed_loop (model M) limits "r67_group" 8 (bodyCandidate55 8192 16384 128 128)
    (fun _ => AxesCandidate55 128 128) p.val (preparedCandidate55 M 8192 16384 128 128 s) advance
  rw [← widthCandidate55_exact, splitCandidate55]
  exact ⟨t, started.concat loop⟩

end

section
open LatentDot70

attribute [local irreducible] prepare work in
private theorem latent (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((canonical.drop 367).take 8) s t := by
  let a := prepare M 1024 128 s
  let axes := prepared M 1024 128 s
  let t := work M 1024 128 a.val axes
  have started : Trace (model M) limits (start 1024 128) s a.val :=
    ⟨a.property, safePrepare M 1024 128 s limits⟩
  have computed : Trace (model M) limits (body 1024 128) a.val t.val :=
    ⟨t.property, safeWork M 1024 128 a.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  rw [← code_exact, split]
  exact ⟨t.val, started.concat computed⟩
end

attribute [local irreducible] CandidateWiden68.evaluate in
private theorem stage357 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 524288) :
    ∃ t, Trace (model M) limits (CandidateWiden68.code rows).surfaceBody s t := by
  let a := CandidateWiden68.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 524288 ≤ limits "candidate_vto_copy_27")
  exact ⟨a.val, ⟨a.property, CandidateWiden68.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] CandidateWiden69.evaluate in
private theorem stage362 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) :
    ∃ t, Trace (model M) limits (CandidateWiden69.code rows).surfaceBody s t := by
  let a := CandidateWiden69.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 65536 ≤ limits "candidate_vto_copy_28")
  exact ⟨a.val, ⟨a.property, CandidateWiden69.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage71.evaluate in
private theorem stage375 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) :
    ∃ t, Trace (model M) limits (SecondStage71.code rows).surfaceBody s t := by
  let a := SecondStage71.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vadd_8")
  exact ⟨a.val, ⟨a.property, SecondStage71.safe M rows s limits (by decide +kernel) (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage72.evaluate in
private theorem stage380 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) :
    ∃ t, Trace (model M) limits (SecondStage72.code rows).surfaceBody s t := by
  let a := SecondStage72.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vmul_20")
  exact ⟨a.val, ⟨a.property, SecondStage72.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage73.evaluate in
private theorem stage385 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) :
    ∃ t, Trace (model M) limits (SecondStage73.code rows).surfaceBody s t := by
  let a := SecondStage73.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 128 ≤ limits "candidate_vadd_9")
  exact ⟨a.val, ⟨a.property, SecondStage73.safe M rows s limits fit cap⟩⟩

attribute [local irreducible] SecondStage74.evaluate in
private theorem stage389 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) :
    ∃ t, Trace (model M) limits (SecondStage74.code rows).surfaceBody s t := by
  let a := SecondStage74.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 128 ≤ limits "candidate_vsub_3")
  exact ⟨a.val, ⟨a.property, SecondStage74.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage75.evaluate in
private theorem stage393 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 16384) :
    ∃ t, Trace (model M) limits (SecondStage75.code rows).surfaceBody s t := by
  let a := SecondStage75.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 16384 ≤ limits "candidate_vgt_1")
  exact ⟨a.val, ⟨a.property, SecondStage75.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage76.evaluate in
private theorem stage397 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) :
    ∃ t, Trace (model M) limits (SecondStage76.code rows).surfaceBody s t := by
  let a := SecondStage76.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vmasked_fill_3")
  exact ⟨a.val, ⟨a.property, SecondStage76.safe M rows s limits (by decide +kernel) (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage77.evaluate in
private theorem stage402 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) :
    ∃ t, Trace (model M) limits (SecondStage77.code rows).surfaceBody s t := by
  let a := SecondStage77.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vsoftmax_1")
  exact ⟨a.val, ⟨a.property, SecondStage77.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] SecondStage78.evaluate in
private theorem stage413 (M : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) :
    ∃ t, Trace (model M) limits (SecondStage78.code rows).surfaceBody s t := by
  let a := SecondStage78.evaluate M rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vto_copy_29")
  exact ⟨a.val, ⟨a.property, SecondStage78.safe M rows s limits (by decide +kernel) fit cap⟩⟩

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate
  ComputeKernel.surfaceBody in
private theorem donor (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((canonical.drop 353).take 65) s t := by
  obtain ⟨s1, r0⟩ := rotary M s
  obtain ⟨s2, code1⟩ := stage357 M s1 524288 (Nat.le_refl _)
  have r1 := bind code1 CandidateWiden68.code_exact
  obtain ⟨s3, code2⟩ := stage362 M s2 65536 (Nat.le_refl _)
  have r2 := bind code2 CandidateWiden69.code_exact
  obtain ⟨s4, r3⟩ := latent M s3
  obtain ⟨s5, code4⟩ := stage375 M s4 131072 (Nat.le_refl _)
  have r4 := bind code4 SecondStage71.code_exact
  obtain ⟨s6, code5⟩ := stage380 M s5 131072 (Nat.le_refl _)
  have r5 := bind code5 SecondStage72.code_exact
  obtain ⟨s7, code6⟩ := stage385 M s6 128 (Nat.le_refl _)
  have r6 := bind code6 SecondStage73.code_exact
  obtain ⟨s8, code7⟩ := stage389 M s7 128 (Nat.le_refl _)
  have r7 := bind code7 SecondStage74.code_exact
  obtain ⟨s9, code8⟩ := stage393 M s8 16384 (Nat.le_refl _)
  have r8 := bind code8 SecondStage75.code_exact
  obtain ⟨s10, code9⟩ := stage397 M s9 131072 (Nat.le_refl _)
  have r9 := bind code9 SecondStage76.code_exact
  obtain ⟨s11, code10⟩ := stage402 M s10 131072 (Nat.le_refl _)
  have r10 := bind code10 SecondStage77.code_exact
  obtain ⟨s12, code11⟩ := stage413 M s11 131072 (Nat.le_refl _)
  have r11 := bind code11 SecondStage78.code_exact
  have partition :
    ((canonical.drop 353).take 4) ++ (((canonical.drop 357).take 5) ++ (((canonical.drop 362).take 5) ++ (((canonical.drop 367).take 8) ++ (((canonical.drop 375).take 5) ++ (((canonical.drop 380).take 5) ++ (((canonical.drop 385).take 4) ++ (((canonical.drop 389).take 4) ++ (((canonical.drop 393).take 4) ++ (((canonical.drop 397).take 5) ++ (((canonical.drop 402).take 11) ++ (((canonical.drop 413).take 5)))))))))))) = (canonical.drop 353).take 65 := by
    rw [show ((canonical.drop 402).take 11) ++ ((canonical.drop 413).take 5) =
          (canonical.drop 402).take 16 from adjacent canonical 402 11 5,
      show ((canonical.drop 397).take 5) ++ ((canonical.drop 402).take 16) =
          (canonical.drop 397).take 21 from adjacent canonical 397 5 16,
      show ((canonical.drop 393).take 4) ++ ((canonical.drop 397).take 21) =
          (canonical.drop 393).take 25 from adjacent canonical 393 4 21,
      show ((canonical.drop 389).take 4) ++ ((canonical.drop 393).take 25) =
          (canonical.drop 389).take 29 from adjacent canonical 389 4 25,
      show ((canonical.drop 385).take 4) ++ ((canonical.drop 389).take 29) =
          (canonical.drop 385).take 33 from adjacent canonical 385 4 29,
      show ((canonical.drop 380).take 5) ++ ((canonical.drop 385).take 33) =
          (canonical.drop 380).take 38 from adjacent canonical 380 5 33,
      show ((canonical.drop 375).take 5) ++ ((canonical.drop 380).take 38) =
          (canonical.drop 375).take 43 from adjacent canonical 375 5 38,
      show ((canonical.drop 367).take 8) ++ ((canonical.drop 375).take 43) =
          (canonical.drop 367).take 51 from adjacent canonical 367 8 43,
      show ((canonical.drop 362).take 5) ++ ((canonical.drop 367).take 51) =
          (canonical.drop 362).take 56 from adjacent canonical 362 5 51,
      show ((canonical.drop 357).take 5) ++ ((canonical.drop 362).take 56) =
          (canonical.drop 357).take 61 from adjacent canonical 357 5 56,
      show ((canonical.drop 353).take 4) ++ ((canonical.drop 357).take 61) =
          (canonical.drop 353).take 65 from adjacent canonical 353 4 61]
  exact ⟨s12, bind (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9.concat (r10.concat (r11)))))))))))) partition⟩

private theorem remapped (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) bounds ((source.drop 398).take 65) s t := by
  obtain ⟨t, ran⟩ := donor M (relabel names.symm s)
  obtain ⟨executed, safe⟩ := CandidateSecondAttentionBinding.bind.transfer (model M) bounds s t ran.ran ran.safe
  exact ⟨relabel names t, ⟨executed, safe⟩⟩

attribute [local irreducible] CandidateSecondWiden.Query.evaluate CandidateSecondWiden.Key.evaluate Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) bounds ((source.drop 388).take 75) s t := by
  let a := (CandidateSecondWiden.Query.evaluate M 65536 s).val
  let b := (CandidateSecondWiden.Key.evaluate M 8192 a).val
  have q := bind (CandidateSecondWiden.Query.trace M 65536 s bounds (by decide)
    (by decide +kernel) (by decide +kernel)) CandidateSecondWiden.Query.source
  have k := bind (CandidateSecondWiden.Key.trace M 8192 a bounds (by decide)
    (by decide +kernel) (by decide +kernel)) CandidateSecondWiden.Key.source
  obtain ⟨t, ran⟩ := remapped M b
  have tail : ((source.drop 393).take 5) ++ ((source.drop 398).take 65) =
      (source.drop 393).take 70 := adjacent source 393 5 65
  have entire : ((source.drop 388).take 5) ++ (((source.drop 393).take 5) ++
      ((source.drop 398).take 65)) = (source.drop 388).take 75 := by
    rw [tail]
    exact adjacent source 388 5 70
  exact ⟨t, bind (q.concat (k.concat ran)) entire⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSecondRun
