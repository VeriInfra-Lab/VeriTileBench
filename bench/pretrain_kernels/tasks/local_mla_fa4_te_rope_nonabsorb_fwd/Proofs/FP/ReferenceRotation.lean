import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 23000000

private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev one16 := FP.cast .bf16 .ieeeValue one32

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem bind {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace M bounds a s t) (same : a = b) : Trace M bounds b s t := same ▸ ran

attribute [local irreducible] OriginalRotationCode.QueryEvenDirect.evaluate in
private theorem stage_0 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (input1 : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryEvenDirect.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_17" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_17" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryEvenDirect.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryEvenDirect M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QueryOddCross.evaluate in
private theorem stage_1 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (input1 : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryOddCross.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_18" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_18" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryOddCross.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryOddCross M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QuerySubtract.evaluate in
private theorem stage_2 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmul_17" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vmul_18" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QuerySubtract.code rows).surfaceBody s t ∧
      MemoryAs t "vsub" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vsub" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QuerySubtract.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QuerySubtract M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QueryOddDirect.evaluate in
private theorem stage_3 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (input1 : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryOddDirect.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_19" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_19" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryOddDirect.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryOddDirect M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QueryEvenCross.evaluate in
private theorem stage_4 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (input1 : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryEvenCross.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_20" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_20" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryEvenCross.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryEvenCross M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QueryAdd.evaluate in
private theorem stage_5 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmul_19" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vmul_20" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryAdd.code rows).surfaceBody s t ∧
      MemoryAs t "vadd_4" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vadd_4" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryAdd.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryAdd M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.QueryPack.evaluate in
private theorem stage_6 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "vsub" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vadd_4" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.QueryPack.code rows).surfaceBody s t ∧
      MemoryAs t "vcat_2" 64 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vcat_2" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.QueryPack.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.QueryPack M rows s complete input0 input1⟩

attribute [local irreducible] ReferenceRotationCode.KeyEvenDirect.evaluate in
private theorem stage_7 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (input1 : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds (ReferenceRotationCode.KeyEvenDirect.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_21" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_21" := fit.trans (by decide +kernel)
  have ran := ReferenceRotationCode.KeyEvenDirect.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, ReferenceRotationWords.KeyEvenDirect M rows s complete input0 input1⟩

attribute [local irreducible] ReferenceRotationCode.KeyOddCross.evaluate in
private theorem stage_8 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (input1 : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (ReferenceRotationCode.KeyOddCross.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_22" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_22" := fit.trans (by decide +kernel)
  have ran := ReferenceRotationCode.KeyOddCross.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, ReferenceRotationWords.KeyOddCross M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.KeySubtract.evaluate in
private theorem stage_9 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmul_21" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vmul_22" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.KeySubtract.code rows).surfaceBody s t ∧
      MemoryAs t "vsub_1" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vsub_1" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.KeySubtract.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.KeySubtract M rows s complete input0 input1⟩

attribute [local irreducible] ReferenceRotationCode.KeyOddDirect.evaluate in
private theorem stage_10 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (input1 : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds (ReferenceRotationCode.KeyOddDirect.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_23" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_23" := fit.trans (by decide +kernel)
  have ran := ReferenceRotationCode.KeyOddDirect.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, ReferenceRotationWords.KeyOddDirect M rows s complete input0 input1⟩

attribute [local irreducible] ReferenceRotationCode.KeyEvenCross.evaluate in
private theorem stage_11 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (input1 : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (ReferenceRotationCode.KeyEvenCross.code rows).surfaceBody s t ∧
      MemoryAs t "vmul_24" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vmul_24" := fit.trans (by decide +kernel)
  have ran := ReferenceRotationCode.KeyEvenCross.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, ReferenceRotationWords.KeyEvenCross M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.KeyAdd.evaluate in
private theorem stage_12 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 32 ≤ rows)
    (input0 : MemoryAs s "vmul_23" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vmul_24" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.KeyAdd.code rows).surfaceBody s t ∧
      MemoryAs t "vadd_5" 32 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vadd_5" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.KeyAdd.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.KeyAdd M rows s complete input0 input1⟩

attribute [local irreducible] OriginalRotationCode.KeyPack.evaluate in
private theorem stage_13 (M : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "vsub_1" 32 (fun _ => bf plus16))
    (input1 : MemoryAs s "vadd_5" 32 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) bounds (OriginalRotationCode.KeyPack.code rows).surfaceBody s t ∧
      MemoryAs t "vcat_3" 64 (fun _ => bf plus16) := by
  have outFit : rows ≤ bounds "vcat_3" := fit.trans (by decide +kernel)
  have ran := OriginalRotationCode.KeyPack.trace M rows s bounds fit (by decide +kernel) (by decide +kernel) outFit
  exact ⟨_, ran, OriginalRotationWords.KeyPack M rows s complete input0 input1⟩

private theorem adjacent (body : List ComputeStmt) (offset first next : Nat) :
    (body.drop offset).take first ++ (body.drop (offset + first)).take next =
     (body.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

private abbrev rotarySource := (source.drop 272).take 70

structure Projected (s : State Word) : Prop where
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (VeriTile.Triton.FP.NonAbsorbWideScore.oldCausalWord i))
  query : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  keyValue : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

structure Result (s : State Word) : Prop where
  query : MemoryAs s "vcat_2" 64 (fun _ => bf plus16)
  key : MemoryAs s "vcat_3" 64 (fun _ => bf plus16)
  projected : Projected s

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.original in
theorem execute (M : Algebra Word) (s : State Word) (projected : Projected s)
    (trig : OriginalTrigRun.Values s) :
    ∃ t, Trace (model M) bounds rotarySource s t ∧ Result t := by
  obtain ⟨s1, a0, w0⟩ := stage_0 M s 65536 (Nat.le_refl _) (by decide)
    projected.query trig.cos
  have r0 := bind a0 ReferenceRotationCode.QueryEvenDirect.source
  obtain ⟨s2, a1, w1⟩ := stage_1 M s1 65536 (Nat.le_refl _) (by decide)
    (keep (r0) (by decide +kernel) projected.query) (keep (r0) (by decide +kernel) trig.sin)
  have r1 := bind a1 ReferenceRotationCode.QueryOddCross.source
  obtain ⟨s3, a2, w2⟩ := stage_2 M s2 65536 (Nat.le_refl _) (by decide)
    (keep (r1) (by decide +kernel) w0) w1
  have r2 := bind a2 ReferenceRotationCode.QuerySubtract.source
  obtain ⟨s4, a3, w3⟩ := stage_3 M s3 65536 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2))) (by decide +kernel) projected.query) (keep (r0.concat (r1.concat (r2))) (by decide +kernel) trig.cos)
  have r3 := bind a3 ReferenceRotationCode.QueryOddDirect.source
  obtain ⟨s5, a4, w4⟩ := stage_4 M s4 65536 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3)))) (by decide +kernel) projected.query) (keep (r0.concat (r1.concat (r2.concat (r3)))) (by decide +kernel) trig.sin)
  have r4 := bind a4 ReferenceRotationCode.QueryEvenCross.source
  obtain ⟨s6, a5, w5⟩ := stage_5 M s5 65536 (Nat.le_refl _) (by decide)
    (keep (r4) (by decide +kernel) w3) w4
  have r5 := bind a5 ReferenceRotationCode.QueryAdd.source
  obtain ⟨s7, a6, w6⟩ := stage_6 M s6 131072 (Nat.le_refl _) (by decide)
    (keep (r3.concat (r4.concat (r5))) (by decide +kernel) w2) w5
  have r6 := bind a6 ReferenceRotationCode.QueryPack.source
  obtain ⟨s8, a7, w7⟩ := stage_7 M s7 8192 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6))))))) (by decide +kernel) projected.latent) (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6))))))) (by decide +kernel) trig.cos)
  have r7 := bind a7 ReferenceRotationCode.KeyEvenDirect.source
  obtain ⟨s9, a8, w8⟩ := stage_8 M s8 8192 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7)))))))) (by decide +kernel) projected.latent) (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7)))))))) (by decide +kernel) trig.sin)
  have r8 := bind a8 ReferenceRotationCode.KeyOddCross.source
  obtain ⟨s10, a9, w9⟩ := stage_9 M s9 8192 (Nat.le_refl _) (by decide)
    (keep (r8) (by decide +kernel) w7) w8
  have r9 := bind a9 ReferenceRotationCode.KeySubtract.source
  obtain ⟨s11, a10, w10⟩ := stage_10 M s10 8192 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9)))))))))) (by decide +kernel) projected.latent) (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9)))))))))) (by decide +kernel) trig.cos)
  have r10 := bind a10 ReferenceRotationCode.KeyOddDirect.source
  obtain ⟨s12, a11, w11⟩ := stage_11 M s11 8192 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9.concat (r10))))))))))) (by decide +kernel) projected.latent) (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9.concat (r10))))))))))) (by decide +kernel) trig.sin)
  have r11 := bind a11 ReferenceRotationCode.KeyEvenCross.source
  obtain ⟨s13, a12, w12⟩ := stage_12 M s12 8192 (Nat.le_refl _) (by decide)
    (keep (r11) (by decide +kernel) w10) w11
  have r12 := bind a12 ReferenceRotationCode.KeyAdd.source
  obtain ⟨s14, a13, w13⟩ := stage_13 M s13 16384 (Nat.le_refl _) (by decide)
    (keep (r10.concat (r11.concat (r12))) (by decide +kernel) w9) w12
  have r13 := bind a13 ReferenceRotationCode.KeyPack.source
  have partition :
    ((source.drop 272).take 5) ++ (((source.drop 277).take 5) ++ (((source.drop 282).take 5) ++ (((source.drop 287).take 5) ++ (((source.drop 292).take 5) ++ (((source.drop 297).take 5) ++ (((source.drop 302).take 5) ++ (((source.drop 307).take 5) ++ (((source.drop 312).take 5) ++ (((source.drop 317).take 5) ++ (((source.drop 322).take 5) ++ (((source.drop 327).take 5) ++ (((source.drop 332).take 5) ++ (((source.drop 337).take 5)))))))))))))) = rotarySource := by
    rw [show ((source.drop 332).take 5) ++ ((source.drop 337).take 5) =
          (source.drop 332).take 10 from (adjacent source 332 5 5),
      show ((source.drop 327).take 5) ++ ((source.drop 332).take 10) =
          (source.drop 327).take 15 from (adjacent source 327 5 10),
      show ((source.drop 322).take 5) ++ ((source.drop 327).take 15) =
          (source.drop 322).take 20 from (adjacent source 322 5 15),
      show ((source.drop 317).take 5) ++ ((source.drop 322).take 20) =
          (source.drop 317).take 25 from (adjacent source 317 5 20),
      show ((source.drop 312).take 5) ++ ((source.drop 317).take 25) =
          (source.drop 312).take 30 from (adjacent source 312 5 25),
      show ((source.drop 307).take 5) ++ ((source.drop 312).take 30) =
          (source.drop 307).take 35 from (adjacent source 307 5 30),
      show ((source.drop 302).take 5) ++ ((source.drop 307).take 35) =
          (source.drop 302).take 40 from (adjacent source 302 5 35),
      show ((source.drop 297).take 5) ++ ((source.drop 302).take 40) =
          (source.drop 297).take 45 from (adjacent source 297 5 40),
      show ((source.drop 292).take 5) ++ ((source.drop 297).take 45) =
          (source.drop 292).take 50 from (adjacent source 292 5 45),
      show ((source.drop 287).take 5) ++ ((source.drop 292).take 50) =
          (source.drop 287).take 55 from (adjacent source 287 5 50),
      show ((source.drop 282).take 5) ++ ((source.drop 287).take 55) =
          (source.drop 282).take 60 from (adjacent source 282 5 55),
      show ((source.drop 277).take 5) ++ ((source.drop 282).take 60) =
          (source.drop 277).take 65 from (adjacent source 277 5 60),
      show ((source.drop 272).take 5) ++ ((source.drop 277).take 65) =
          (source.drop 272).take 70 from (adjacent source 272 5 65)]
  have rotated := bind (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8.concat (r9.concat (r10.concat (r11.concat (r12.concat (r13)))))))))))))) partition
  refine ⟨s14, rotated, ⟨?_, w13, ?_⟩⟩
  · exact keep (r7.concat (r8.concat (r9.concat (r10.concat (r11.concat (r12.concat (r13))))))) (by decide +kernel) w6
  · exact ⟨keep rotated (by decide +kernel) projected.mask,
      keep rotated (by decide +kernel) projected.query,
      keep rotated (by decide +kernel) projected.latent,
      keep rotated (by decide +kernel) projected.keyValue,
      keep rotated (by decide +kernel) projected.outputWeight⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotation
