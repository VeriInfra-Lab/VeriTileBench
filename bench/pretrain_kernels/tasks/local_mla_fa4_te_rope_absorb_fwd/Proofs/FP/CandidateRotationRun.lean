import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotarySeed
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotationRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs fp bf headLane initialLatent model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open CandidateRotationCode CandidateTrigCode
open CandidateAngles (OriginLanes)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private abbrev source := Kernels.candidate.surfaceBody
private abbrev one16 := FP.cast .bf16 .ieeeValue one32
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend (withKeyWidth rest)
private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile (withKeyWidth rest))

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

attribute [local irreducible] QueryCosine.evaluate in
private theorem query_0 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (QueryCosine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vcos_2" 64 (fun _ => fp one32) := by
  have cap : rows ≤ bounds "candidate_vcos_2" := fit.trans (by decide +kernel)
  have ran := QueryCosine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.query_cosine (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] QueryCosineCast.evaluate in
private theorem query_1 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vcos_2" 64 (fun _ => fp one32)) :
    ∃ t, Trace (backend rest) bounds (QueryCosineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_24" 64 (fun _ => bf one16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_24" := fit.trans (by decide +kernel)
  have ran := QueryCosineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.query_cosine_cast (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] QuerySine.evaluate in
private theorem query_2 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (QuerySine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vsin_2" 64 (fun _ => fp zero32) := by
  have cap : rows ≤ bounds "candidate_vsin_2" := fit.trans (by decide +kernel)
  have ran := QuerySine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.query_sine (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] QuerySineCast.evaluate in
private theorem query_3 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vsin_2" 64 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) bounds (QuerySineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_25" 64 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_25" := fit.trans (by decide +kernel)
  have ran := QuerySineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.query_sine_cast (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] QueryOdd.evaluate in
private theorem query_4 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 65536) (complete : 512 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0))))) :
    ∃ t, Trace (backend rest) bounds (QueryOdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vneg" 512 (fun _ => bf minus16) := by
  have cap : rows ≤ bounds "candidate_vneg" := fit.trans (by decide +kernel)
  have ran := QueryOdd.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.QueryOdd (primitive rest) rows s complete
    (AngleWords.negate_positive_zero (withKeyWidth rest)) input0⟩

attribute [local irreducible] QueryExchange.evaluate in
private theorem query_5 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (complete : 1024 ≤ rows)
    (input0 : MemoryAs s "candidate_vneg" 512 (fun _ => bf minus16))
    (input1 : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0))))) :
    ∃ t, Trace (backend rest) bounds (QueryExchange.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vstack" 1024 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vstack" := fit.trans (by decide +kernel)
  have ran := QueryExchange.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.QueryExchange (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] QueryDirect.evaluate in
private theorem query_6 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (complete : 1024 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (input1 : MemoryAs s "candidate_vto_copy_24" 64 (fun _ => bf one16)) :
    ∃ t, Trace (backend rest) bounds (QueryDirect.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_19" 1024 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vmul_19" := fit.trans (by decide +kernel)
  have ran := QueryDirect.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.QueryDirect (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] QueryCross.evaluate in
private theorem query_7 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (complete : 1024 ≤ rows)
    (input0 : MemoryAs s "candidate_vstack" 1024 (fun i => bf (CandidateRotationWords.alternating i)))
    (input1 : MemoryAs s "candidate_vto_copy_25" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds (QueryCross.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_20" 1024 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vmul_20" := fit.trans (by decide +kernel)
  have ran := QueryCross.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.QueryCross (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] QueryAdd.evaluate in
private theorem query_8 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 131072) (complete : 1024 ≤ rows)
    (input0 : MemoryAs s "candidate_vmul_19" 1024 (fun _ => bf plus16))
    (input1 : MemoryAs s "candidate_vmul_20" 1024 (fun i => bf (CandidateRotationWords.alternating i))) :
    ∃ t, Trace (backend rest) bounds (QueryAdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vadd_4" 1024 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vadd_4" := fit.trans (by decide +kernel)
  have ran := QueryAdd.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.QueryAdd (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] Kernels.candidate in
theorem query (rest : Algebra Word) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" (fun _ => zero32))
    (projected : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0))))) :
    ∃ t, Trace (backend rest) bounds ((source.drop 211).take 45) s t ∧
      MemoryAs t "candidate_vadd_4" 1024 (fun _ => bf plus16) := by
  obtain ⟨s1, a0, w0⟩ := query_0 rest s 8192 (Nat.le_refl _) (by decide)
    angles
  have r0 := bind a0 QueryCosine.source
  obtain ⟨s2, a1, w1⟩ := query_1 rest s1 8192 (Nat.le_refl _) (by decide)
    w0
  have r1 := bind a1 QueryCosineCast.source
  obtain ⟨s3, a2, w2⟩ := query_2 rest s2 8192 (Nat.le_refl _) (by decide)
    (keep_angles (r0.concat (r1)) (by decide +kernel) angles)
  have r2 := bind a2 QuerySine.source
  obtain ⟨s4, a3, w3⟩ := query_3 rest s3 8192 (Nat.le_refl _) (by decide)
    w2
  have r3 := bind a3 QuerySineCast.source
  obtain ⟨s5, a4, w4⟩ := query_4 rest s4 65536 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3)))) (by decide +kernel) projected)
  have r4 := bind a4 QueryOdd.source
  obtain ⟨s6, a5, w5⟩ := query_5 rest s5 131072 (Nat.le_refl _) (by decide)
    w4 (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4))))) (by decide +kernel) projected)
  have r5 := bind a5 QueryExchange.source
  obtain ⟨s7, a6, w6⟩ := query_6 rest s6 131072 (Nat.le_refl _) (by decide)
    (keep (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5)))))) (by decide +kernel) projected) (keep (r2.concat (r3.concat (r4.concat (r5)))) (by decide +kernel) w1)
  have r6 := bind a6 QueryDirect.source
  obtain ⟨s8, a7, w7⟩ := query_7 rest s7 131072 (Nat.le_refl _) (by decide)
    (keep (r6) (by decide +kernel) w5) (keep (r4.concat (r5.concat (r6))) (by decide +kernel) w3)
  have r7 := bind a7 QueryCross.source
  obtain ⟨s9, a8, w8⟩ := query_8 rest s8 131072 (Nat.le_refl _) (by decide)
    (keep (r7) (by decide +kernel) w6) w7
  have r8 := bind a8 QueryAdd.source
  have partition :
    ((source.drop 211).take 5) ++ (((source.drop 216).take 5) ++ (((source.drop 221).take 5) ++ (((source.drop 226).take 5) ++ (((source.drop 231).take 5) ++ (((source.drop 236).take 5) ++ (((source.drop 241).take 5) ++ (((source.drop 246).take 5) ++ (((source.drop 251).take 5))))))))) = (source.drop 211).take 45 := by
    rw [show ((source.drop 246).take 5) ++ ((source.drop 251).take 5) =
          (source.drop 246).take 10 from adjacent source 246 5 5,
      show ((source.drop 241).take 5) ++ ((source.drop 246).take 10) =
          (source.drop 241).take 15 from adjacent source 241 5 10,
      show ((source.drop 236).take 5) ++ ((source.drop 241).take 15) =
          (source.drop 236).take 20 from adjacent source 236 5 15,
      show ((source.drop 231).take 5) ++ ((source.drop 236).take 20) =
          (source.drop 231).take 25 from adjacent source 231 5 20,
      show ((source.drop 226).take 5) ++ ((source.drop 231).take 25) =
          (source.drop 226).take 30 from adjacent source 226 5 25,
      show ((source.drop 221).take 5) ++ ((source.drop 226).take 30) =
          (source.drop 221).take 35 from adjacent source 221 5 30,
      show ((source.drop 216).take 5) ++ ((source.drop 221).take 35) =
          (source.drop 216).take 40 from adjacent source 216 5 35,
      show ((source.drop 211).take 5) ++ ((source.drop 216).take 40) =
          (source.drop 211).take 45 from adjacent source 211 5 40]
  exact ⟨s9, bind (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (r8))))))))) partition, w8⟩

#axiomsClean query

attribute [local irreducible] KeyCosine.evaluate in
private theorem key_0 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (KeyCosine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vcos_3" 64 (fun _ => fp one32) := by
  have cap : rows ≤ bounds "candidate_vcos_3" := fit.trans (by decide +kernel)
  have ran := KeyCosine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_cosine (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] KeyCosineCast.evaluate in
private theorem key_1 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vcos_3" 64 (fun _ => fp one32)) :
    ∃ t, Trace (backend rest) bounds (KeyCosineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_26" 64 (fun _ => bf one16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_26" := fit.trans (by decide +kernel)
  have ran := KeyCosineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_cosine_cast (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] KeySine.evaluate in
private theorem key_2 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds (KeySine.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vsin_3" 64 (fun _ => fp zero32) := by
  have cap : rows ≤ bounds "candidate_vsin_3" := fit.trans (by decide +kernel)
  have ran := KeySine.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_sine (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] KeySineCast.evaluate in
private theorem key_3 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vsin_3" 64 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) bounds (KeySineCast.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vto_copy_27" 64 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vto_copy_27" := fit.trans (by decide +kernel)
  have ran := KeySineCast.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, TrigReadback.key_sine_cast (withKeyWidth rest) rows s complete input0⟩

attribute [local irreducible] KeyOdd.evaluate in
private theorem key_4 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 8192) (complete : 64 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512))))) :
    ∃ t, Trace (backend rest) bounds (KeyOdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vneg_1" 64 (fun _ => bf minus16) := by
  have cap : rows ≤ bounds "candidate_vneg_1" := fit.trans (by decide +kernel)
  have ran := KeyOdd.trace (primitive rest) rows s bounds fit (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyOdd (primitive rest) rows s complete
    (AngleWords.negate_positive_zero (withKeyWidth rest)) input0⟩

attribute [local irreducible] KeyExchange.evaluate in
private theorem key_5 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vneg_1" 64 (fun _ => bf minus16))
    (input1 : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512))))) :
    ∃ t, Trace (backend rest) bounds (KeyExchange.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vstack_1" 128 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vstack_1" := fit.trans (by decide +kernel)
  have ran := KeyExchange.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyExchange (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] KeyDirect.evaluate in
private theorem key_6 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (input1 : MemoryAs s "candidate_vto_copy_26" 64 (fun _ => bf one16)) :
    ∃ t, Trace (backend rest) bounds (KeyDirect.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_21" 128 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vmul_21" := fit.trans (by decide +kernel)
  have ran := KeyDirect.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyDirect (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] KeyCross.evaluate in
private theorem key_7 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vstack_1" 128 (fun i => bf (CandidateRotationWords.alternating i)))
    (input1 : MemoryAs s "candidate_vto_copy_27" 64 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds (KeyCross.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vmul_22" 128 (fun i => bf (CandidateRotationWords.alternating i)) := by
  have cap : rows ≤ bounds "candidate_vmul_22" := fit.trans (by decide +kernel)
  have ran := KeyCross.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyCross (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] KeyAdd.evaluate in
private theorem key_8 (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 16384) (complete : 128 ≤ rows)
    (input0 : MemoryAs s "candidate_vmul_21" 128 (fun _ => bf plus16))
    (input1 : MemoryAs s "candidate_vmul_22" 128 (fun i => bf (CandidateRotationWords.alternating i))) :
    ∃ t, Trace (backend rest) bounds (KeyAdd.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vadd_5" 128 (fun _ => bf plus16) := by
  have cap : rows ≤ bounds "candidate_vadd_5" := fit.trans (by decide +kernel)
  have ran := KeyAdd.trace (primitive rest) rows s bounds fit (by decide +kernel) (by decide +kernel) cap
  exact ⟨_, ran, CandidateRotationWords.KeyAdd (primitive rest) rows s complete input0 input1⟩

attribute [local irreducible] Kernels.candidate in
theorem key (rest : Algebra Word) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" (fun _ => zero32))
    (projected : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512))))) :
    ∃ t, Trace (backend rest) bounds ((source.drop 256).take 45) s t ∧
      MemoryAs t "candidate_vadd_5" 128 (fun _ => bf plus16) := by
  obtain ⟨s1, a0, w0⟩ := key_0 rest s 8192 (Nat.le_refl _) (by decide)
    angles
  have r0 := bind a0 KeyCosine.source
  obtain ⟨s2, a1, w1⟩ := key_1 rest s1 8192 (Nat.le_refl _) (by decide)
    w0
  have r1 := bind a1 KeyCosineCast.source
  obtain ⟨s3, a2, w2⟩ := key_2 rest s2 8192 (Nat.le_refl _) (by decide)
    (keep_angles (r0.concat (r1)) (by decide +kernel) angles)
  have r2 := bind a2 KeySine.source
  obtain ⟨s4, a3, w3⟩ := key_3 rest s3 8192 (Nat.le_refl _) (by decide)
    w2
  have r3 := bind a3 KeySineCast.source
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
  have r7 := bind a7 KeyCross.source
  obtain ⟨s9, a8, w8⟩ := key_8 rest s8 16384 (Nat.le_refl _) (by decide)
    (keep (r7) (by decide +kernel) w6) w7
  have r8 := bind a8 KeyAdd.source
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

#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotationRun
