import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf read_bf initialLatent model witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open CandidateKeyRotationCode
open CandidateTrigCode
open CandidateRotationWords (alternating)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private abbrev bounds := BufferBounds.bounds
private abbrev source := SourceLayout.candidate
private abbrev one16 := FP.cast .bf16 .ieeeValue one32
private abbrev backend (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend (withKeyWidth rest)
private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile (withKeyWidth (withSincos rest)))

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem keep_angles {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids "candidate_vmul_18") = Bool.true)
    (data : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    OriginLanes t "candidate_vmul_18" (fun _ => zero32) := by
  intro i
  exact (preserved M "candidate_vmul_18" i.val code readonly s t ran.ran).trans (data i)

private theorem bind {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace M bounds a s t) (same : a = b) : Trace M bounds b s t := same ▸ ran

private theorem adjacent (body : List ComputeStmt) (offset first next : Nat) :
    (body.drop offset).take first ++ (body.drop (offset + first)).take next =
     (body.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

private theorem odd_word (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (negate : (model M).unary none (.neg .bf16) (store16 plus16) = store16 minus16)
    (input : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256))))) :
    MemoryAs (KeyOdd.evaluate M rows s).val "candidate_vneg_1" 64 (fun _ => bf minus16) := by
  intro i inside
  have address : i / 32 % 2 * 40960 + i / 64 % 128 * 320 + i % 32 * 2 + 257 = (i / 32 % 2) * 40960 + i % 32 * 2 + 257 := by omega
  have off : ¬ (((i / 32 % 2) * 40960 + i % 32 * 2 + 257) % 320 < 256) := by omega
  simp only [KeyOdd.evaluate]
  rw [dense_at rows "candidate_vneg_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, input _ (by omega), read_bf, decide_eq_false off]
  rw [AngleWords.cast_same]
  exact congrArg (Cell.mk .bf16) negate

private theorem exchange_word (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (odd : MemoryAs s "candidate_vneg_1" 64 (fun _ => bf minus16))
    (even : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256))))) :
    MemoryAs (KeyExchange.evaluate M rows s).val "candidate_vstack_1" 128
      (fun i => bf (alternating i)) := by
  intro i inside
  have oddFit : i / 128 % 128 * 64 + i / 64 % 2 * 32 + i / 2 % 32 < 64 := by omega
  have address : i / 64 % 2 * 40960 + i / 128 % 128 * 320 + i / 2 % 32 * 2 + 256 = i / 64 % 2 * 40960 + i / 2 % 32 * 2 + 256 := by omega
  have off : ¬ ((i / 64 % 2 * 40960 + i / 2 % 32 * 2 + 256) % 320 < 256) := by omega
  simp only [KeyExchange.evaluate]
  rw [dense_at rows "candidate_vstack_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  unfold alternating
  by_cases evenLane : i % 2 = 0
  · have first : i % 2 < 1 := by omega
    rw [if_pos evenLane, odd _ oddFit, read_bf, if_pos first]
    rfl
  · have second : ¬ i % 2 < 1 := by omega
    rw [if_neg evenLane, address, even _ (by omega), read_bf, decide_eq_false off, if_neg second]
    rfl

private theorem direct_word (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (input : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (trig : MemoryAs s "candidate_vto_copy_26" 64 (fun _ => bf one16)) :
    MemoryAs (KeyDirect.evaluate M rows s).val "candidate_vmul_21" 128
      (fun _ => bf plus16) := by
  intro i inside
  have trigAddr : i / 128 % 128 * 64 + i % 64 = i % 64 := by omega
  have address : i / 64 % 2 * 40960 + i / 128 % 128 * 320 + i % 64 + 256 = i / 64 % 2 * 40960 + i % 64 + 256 := by omega
  have off : ¬ ((i / 64 % 2 * 40960 + i % 64 + 256) % 320 < 256) := by omega
  simp only [KeyDirect.evaluate]
  rw [dense_at rows "candidate_vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, trigAddr, input _ (by omega), trig _ (by omega)]
  simp only [read_bf, decide_eq_false off]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf (by decide +kernel : FP.mul .ieeeValue plus16 one16 = plus16)

#axiomsClean odd_word
#axiomsClean exchange_word
#axiomsClean direct_word

attribute [local irreducible] KeyCosine.evaluate in
private theorem key_0 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (KeyCosine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vcos_3" 64 (fun _ => fp one32) := by
  have cap : rows ≤ bounds "candidate_vcos_3" := fit.trans (by decide +kernel)
  have ran := KeyCosine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_cosine (withKeyWidth (withSincos rest)) rows s complete input0⟩

attribute [local irreducible] KeyCosineCast.evaluate in
private theorem key_1 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vcos_3" 64 (fun _ => fp one32)) :
    ∃ t, Trace (backend rest) bounds (KeyCosineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_26" 64 (fun _ => bf one16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_26" := fit.trans (by decide +kernel)
  have ran := KeyCosineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_cosine_cast (withKeyWidth (withSincos rest)) rows s complete input0⟩

attribute [local irreducible] KeySine.evaluate in
private theorem key_2 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (KeySine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vsin_3" 64 (fun _ => fp zero32) := by
  have cap : rows ≤ bounds "candidate_vsin_3" := fit.trans (by decide +kernel)
  have ran := KeySine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_sine (withKeyWidth (withSincos rest)) rows s complete input0⟩

attribute [local irreducible] KeySineCast.evaluate in
private theorem key_3 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vsin_3" 64 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) bounds (KeySineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_27" 64 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_27" := fit.trans (by decide +kernel)
  have ran := KeySineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_sine_cast (withKeyWidth (withSincos rest)) rows s complete input0⟩

attribute [local irreducible] KeyOdd.evaluate in
private theorem key_4 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256))))) :
    ∃ t, Trace (backend rest) bounds (KeyOdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vneg_1" 64 (fun _ => bf minus16) := by
  have cap : rows ≤ bounds "candidate_vneg_1" := fit.trans (by decide +kernel)
  have ran := KeyOdd.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, odd_word (primitive rest) rows s complete
    (AngleWords.negate_positive_zero (withKeyWidth (withSincos rest))) input0⟩

attribute [local irreducible] KeyExchange.evaluate in
private theorem key_5 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vneg_1" 64 (fun _ => bf minus16))
    (input1 : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256))))) :
    ∃ t, Trace (backend rest) bounds (KeyExchange.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vstack_1" 128 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vstack_1" := fit.trans (by decide +kernel)
  have ran := KeyExchange.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, exchange_word (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] KeyDirect.evaluate in
private theorem key_6 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (input1 : MemoryAs s "candidate_vto_copy_26" 64 (fun _ => bf one16)) :
    ∃ t, Trace (backend rest) bounds (KeyDirect.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_21" 128 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vmul_21" := fit.trans (by decide +kernel)
  have ran := KeyDirect.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, direct_word (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] CandidateRotationCode.KeyCross.evaluate in
private theorem key_7 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vstack_1" 128 (fun i => bf (CandidateRotationWords.alternating i)))
    (input1 : MemoryAs s "candidate_vto_copy_27" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds (CandidateRotationCode.KeyCross.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_22" 128 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vmul_22" := fit.trans (by decide +kernel)
  have ran := CandidateRotationCode.KeyCross.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyCross (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] CandidateRotationCode.KeyAdd.evaluate in
private theorem key_8 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vmul_21" 128 (fun _ => bf plus16))
    (input1 : MemoryAs s "candidate_vmul_22" 128 (fun i => bf (CandidateRotationWords.alternating i))) :
    ∃ t, Trace (backend rest) bounds (CandidateRotationCode.KeyAdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vadd_5" 128 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vadd_5" := fit.trans (by decide +kernel)
  have ran := CandidateRotationCode.KeyAdd.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyAdd (primitive rest) rows s complete input0 input1⟩

private theorem cosine_binding :
    (KeyCosine.code 8192).surfaceBody = (source.drop 256).take 5 := rfl

private theorem cosine_cast_binding :
    (KeyCosineCast.code 8192).surfaceBody = (source.drop 261).take 5 := rfl

private theorem sine_binding :
    (KeySine.code 8192).surfaceBody = (source.drop 266).take 5 := rfl

private theorem sine_cast_binding :
    (KeySineCast.code 8192).surfaceBody = (source.drop 271).take 5 := rfl

private theorem cross_binding :
    (CandidateRotationCode.KeyCross.code 16384).surfaceBody = (source.drop 291).take 5 := rfl

private theorem add_binding :
    (CandidateRotationCode.KeyAdd.code 16384).surfaceBody = (source.drop 296).take 5 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" (fun _ => zero32))
    (projected : MemoryAs s "candidate_vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256))))) :
    ∃ t, Trace (backend rest) bounds ((source.drop 256).take 45) s t ∧
      MemoryAs t "candidate_vadd_5" 128 (fun _ => bf plus16) := by
  obtain ⟨s1, a0, w0⟩ := key_0 rest s 8192 (Nat.le_refl _) (by decide)
    angles
  have r0 := bind a0 cosine_binding
  obtain ⟨s2, a1, w1⟩ := key_1 rest s1 8192 (Nat.le_refl _) (by decide)
    w0
  have r1 := bind a1 cosine_cast_binding
  obtain ⟨s3, a2, w2⟩ := key_2 rest s2 8192 (Nat.le_refl _) (by decide)
    (keep_angles (r0.concat (r1)) (by decide +kernel) angles)
  have r2 := bind a2 sine_binding
  obtain ⟨s4, a3, w3⟩ := key_3 rest s3 8192 (Nat.le_refl _) (by decide)
    w2
  have r3 := bind a3 sine_cast_binding
  obtain ⟨s5, a4, w4⟩ := key_4 rest s4 8192 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3)))) (by decide +kernel) projected)
  have r4 := bind a4 KeyOdd.source
  obtain ⟨s6, a5, w5⟩ := key_5 rest s5 16384 (Nat.le_refl _) (by decide)
    w4 (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4))))) (by decide +kernel) projected)
  have r5 := bind a5 KeyExchange.source
  obtain ⟨s7, a6, w6⟩ := key_6 rest s6 16384 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5)))))) (by decide +kernel) projected) (keep (r2.concat (r3.concat (r4.concat (r5)))) (by decide +kernel) w1)
  have r6 := bind a6 KeyDirect.source
  obtain ⟨s8, a7, w7⟩ := key_7 rest s7 16384 (Nat.le_refl _) (by decide)
    (keep (r6) (by decide +kernel) w5) (keep (r4.concat (r5.concat (r6))) (by decide +kernel) w3)
  have r7 := bind a7 cross_binding
  obtain ⟨s9, a8, w8⟩ := key_8 rest s8 16384 (Nat.le_refl _) (by decide)
    (keep (r7) (by decide +kernel) w6) w7
  have r8 := bind a8 add_binding
  have partition :
    ((source.drop 256).take 5) ++ (((source.drop 261).take 5) ++ (((source.drop 266).take 5) ++ (((source.drop 271).take 5) ++ (((source.drop 276).take 5) ++ (((source.drop 281).take 5) ++ (((source.drop 286).take 5) ++ (((source.drop 291).take 5) ++ (((source.drop 296).take 5))))))))) = (source.drop 256).take 45 := by
    rw [show ((source.drop 291).take 5) ++ ((source.drop 296).take 5) =
          (source.drop 291).take 10 from adjacent source 291 5 5,
      show ((source.drop 286).take 5) ++ ((source.drop 291).take 10) =
          (source.drop 286).take 15 from adjacent source 286 5 10,
      show ((source.drop 281).take 5) ++ ((source.drop 286).take 15) =
          (source.drop 281).take 20 from adjacent source 281 5 15,
      show ((source.drop 276).take 5) ++ ((source.drop 281).take 20) =
          (source.drop 276).take 25 from adjacent source 276 5 20,
      show ((source.drop 271).take 5) ++ ((source.drop 276).take 25) =
          (source.drop 271).take 30 from adjacent source 271 5 25,
      show ((source.drop 266).take 5) ++ ((source.drop 271).take 30) =
          (source.drop 266).take 35 from adjacent source 266 5 30,
      show ((source.drop 261).take 5) ++ ((source.drop 266).take 35) =
          (source.drop 261).take 40 from adjacent source 261 5 35,
      show ((source.drop 256).take 5) ++ ((source.drop 261).take 40) =
          (source.drop 256).take 45 from adjacent source 256 5 40]
  exact ⟨s9, bind (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8))))))))) partition, w8⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotation
