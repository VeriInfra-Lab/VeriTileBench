import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.Slice363
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice348

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.HeadPacking

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane read_bf model)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ProjectionSource (body)
open ReferenceSource (limits)
open Matrix.Slice363
open Pointwise.Slice348

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def FirstBF (s : State Word) (buf : RegionName) (side : Bool) : Prop :=
  ∀ (g : Fin 8) (j : Fin 192), ∃ v : FP.Value .bf16,
    s.mem buf (g.val * 192 + j.val) = bf v ∧
    (if j.val = 0 then v = headLane side Bool.true else ∃ sign, v = FP.Value.zero .bf16 sign)

private theorem zero_widen (sign : Bool) :
    FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign) = FP.Value.zero .fp32 sign := by
  cases sign <;> decide +kernel

private theorem query_join (M : Algebra Word) (s : State Word) (n : Nat) (fits : 1536 ≤ n)
    (data : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotary : ZeroMemory s "candidate_vadd_6" 512) :
    FirstBF (At371.evaluate M n s).val "candidate_vcat_6" Bool.true := by
  intro g j
  let addr := g.val * 192 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have finZero : (j = 0) ↔ j.val = 0 := by
    constructor
    · intro same
      exact congrArg Fin.val same
    · intro same
      exact Fin.ext same
  have inside : addr < n := by dsimp [addr]; omega
  have row : addr / 1536 % 32 = 0 := by dsimp [addr]; omega
  have head : addr / 192 % 8 = g.val := by dsimp [addr]; omega
  have lane : addr % 192 = j.val := by dsimp [addr]; omega
  by_cases latent : j.val < 128
  · refine ⟨headLane Bool.true (decide (j.val = 0)), ?_, ?_⟩
    · have address : (g.val * 128 + j.val) / 1024 % 128 * 1536 +
          (g.val * 128 + j.val) / 128 % 8 * 192 + (g.val * 128 + j.val) % 128 = addr := by
        dsimp [addr]
        omega
      simp only [At371.evaluate]
      erw [dense_at n "candidate_vcat_6" _ _ addr inside]
      simp [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
        integralFloorDiv, ofFloat, toFloat, row, head, lane, latent, address,
        Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      have component : (g.val * 128 + j.val) % 128 = j.val % 128 := by omega
      rw [← component, address]
      change Cell.mk .bf16 ((model M).cast none .bf16 .bf16 ((s.mem "candidate_vmm_1" addr).read .bf16)) = _
      rw [data addr (by dsimp [addr]; omega), read_bf, lane]
      by_cases nz : j.val = 0
      · simp only [decide_eq_true nz, decide_eq_true (finZero.mpr nz)]
        rfl
      · simp only [decide_eq_false nz, decide_eq_false (fun h => nz (finZero.mp h))]
        rfl
    · by_cases zero : j.val = 0
      · simp [zero]
      · rw [if_neg zero, decide_eq_false zero]
        exact ⟨Bool.false, rfl⟩
  · have ropeLane : j.val - 128 < 64 := by omega
    let a := g.val * 64 + (j.val - 128)
    obtain ⟨sign, word⟩ := rotary a (by dsimp [a]; omega)
    refine ⟨FP.Value.zero .bf16 sign, ?_, ?_⟩
    · have address : a / 512 % 128 * 512 + a / 64 % 8 * 64 + a % 64 = a := by
        dsimp [a]; omega
      simp only [At371.evaluate]
      erw [dense_at n "candidate_vcat_6" _ _ addr inside]
      simp [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
        integralFloorDiv, ofFloat, toFloat, row, head, lane, latent, ← show g.val * 64 + (j.val - 128) = a from rfl,
        address, Nat.zero_mul, Nat.zero_add]
      have column : a % 64 = (j.val - 128) % 64 := by dsimp [a]; omega
      change Cell.mk .bf16 ((model M).cast none .bf16 .bf16
        ((s.mem "candidate_vadd_6" (a / 512 % 128 * 512 + a / 64 % 8 * 64 + (j.val - 128) % 64)).read .bf16)) = _
      rw [← column, address, word, read_bf]
      cases sign <;> rfl
    · have nonzero : j.val ≠ 0 := by omega
      rw [if_neg nonzero]
      exact ⟨sign, rfl⟩

private theorem key_join (M : Algebra Word) (s : State Word) (n : Nat) (fits : 1536 ≤ n)
    (data : MemoryAs s "candidate_vbmm_2" 131072 (fun i => At363.resultWord (i % 1024)))
    (rotary : KeyReorder.Rotary s KeyReorder.output) :
    FirstBF (At376.evaluate M n s).val "candidate_vcat_7" Bool.false := by
  intro g j
  let addr := g.val * 192 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have finZero : (j = 0) ↔ j.val = 0 := by
    constructor
    · intro same
      exact congrArg Fin.val same
    · intro same
      exact Fin.ext same
  have inside : addr < n := by dsimp [addr]; omega
  have row : addr / 1536 % 128 = 0 := by dsimp [addr]; omega
  have head : addr / 192 % 8 = g.val := by dsimp [addr]; omega
  have lane : addr % 192 = j.val := by dsimp [addr]; omega
  by_cases latent : j.val < 128
  · refine ⟨headLane Bool.false (decide (j.val = 0)), ?_, ?_⟩
    · let a := g.val * 128 + j.val
      have aFit : a < 1024 := by dsimp [a]; omega
      have address : a / 1024 % 128 * 1024 + a / 128 % 8 * 128 + a % 128 = a := by dsimp [a]; omega
      have col : a % 1024 % 128 = j.val := by dsimp [a]; omega
      simp only [At376.evaluate]
      erw [dense_at n "candidate_vcat_7" _ _ addr inside]
      simp [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
        integralFloorDiv, ofFloat, toFloat, row, head, lane, latent,
        show g.val * 128 + j.val = a from rfl, address, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      erw [data a (by omega), read_bf]
      simp only [At363.resultWord, col]
      by_cases nz : j.val = 0
      · simp only [decide_eq_true nz, decide_eq_true (finZero.mpr nz)]
        rfl
      · simp only [decide_eq_false nz, decide_eq_false (fun h => nz (finZero.mp h))]
        rfl
    · by_cases zero : j.val = 0
      · simp [zero]
      · rw [if_neg zero, decide_eq_false zero]
        exact ⟨Bool.false, rfl⟩
  · let k : Fin 64 := ⟨j.val - 128, by omega⟩
    obtain ⟨sign, word⟩ := rotary k
    refine ⟨FP.Value.zero .bf16 sign, ?_, ?_⟩
    · have address : (j.val - 128 + 256) % 320 = 256 + k.val := by dsimp [k]; omega
      simp only [At376.evaluate]
      erw [dense_at n "candidate_vcat_7" _ _ addr inside]
      simp [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
        integralFloorDiv, ofFloat, toFloat, row, head, lane, latent, Nat.zero_mul, Nat.zero_add, address]
      erw [word, read_bf]
      cases sign <;> rfl
    · rw [if_neg (show j.val ≠ 0 by omega)]
      exact ⟨sign, rfl⟩

private theorem query_cast (M : Algebra Word) (s : State Word) (n : Nat) (fits : 18432 ≤ n)
    (input : FirstBF s "candidate_vcat_6" Bool.true) :
    At391.QueryOrigin (At381.evaluate M n s).val := by
  have read (g : Fin 8) (j : Fin 192) (v : FP.Value .bf16)
      (word : s.mem "candidate_vcat_6" (g.val * 192 + j.val) = bf v) :
      (At381.evaluate M n s).val.mem "candidate_vto_copy_29" (g.val * 2304 + j.val) =
        fp (FP.cast .fp32 .ieeeValue v) := by
    let a := g.val * 2304 + j.val
    have hg := g.isLt
    have hj := j.isLt
    have inside : a < n := by dsimp [a]; omega
    have address : a / 192 % 12 * 1536 + a / 2304 % 8 * 192 + a % 192 = g.val * 192 + j.val := by
      dsimp [a]; omega
    simp only [At381.evaluate]
    erw [dense_at n "candidate_vto_copy_29" _ _ a inside]
    simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv, ofFloat, toFloat, address]
    erw [word, read_bf]
    rfl
  constructor
  · intro g
    obtain ⟨v, before, sel⟩ := input g 0
    have current : v = headLane Bool.true Bool.true := by simpa using sel
    simpa [current] using read g 0 v before
  · intro g j nz
    obtain ⟨v, before, sel⟩ := input g j
    rw [if_neg nz] at sel
    obtain ⟨sign, rfl⟩ := sel
    exact ⟨sign, (read g j _ before).trans (congrArg fp (zero_widen sign))⟩

private theorem key_cast (M : Algebra Word) (s : State Word) (n : Nat) (fits : 18432 ≤ n)
    (input : FirstBF s "candidate_vcat_7" Bool.false) :
    At391.KeyOrigin (At386.evaluate M n s).val := by
  have read (g : Fin 8) (j : Fin 192) (v : FP.Value .bf16)
      (word : s.mem "candidate_vcat_7" (g.val * 192 + j.val) = bf v) :
      (At386.evaluate M n s).val.mem "candidate_vto_copy_30" (g.val * 2304 + j.val) =
        fp (FP.cast .fp32 .ieeeValue v) := by
    let a := g.val * 2304 + j.val
    have hg := g.isLt
    have hj := j.isLt
    have inside : a < n := by dsimp [a]; omega
    have address : a / 192 % 12 * 1536 + a / 2304 % 8 * 192 + a % 192 = g.val * 192 + j.val := by
      dsimp [a]; omega
    simp only [At386.evaluate]
    erw [dense_at n "candidate_vto_copy_30" _ _ a inside]
    simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv, ofFloat, toFloat, address]
    erw [word, read_bf]
    rfl
  constructor
  · intro g
    obtain ⟨v, before, sel⟩ := input g 0
    have current : v = headLane Bool.false Bool.true := by simpa using sel
    simpa [current] using read g 0 v before
  · intro g j nz
    obtain ⟨v, before, sel⟩ := input g j
    rw [if_neg nz] at sel
    obtain ⟨sign, rfl⟩ := sel
    exact ⟨sign, (read g j _ before).trans (congrArg fp (zero_widen sign))⟩

theorem execute (M : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (qrot : ZeroMemory s "candidate_vadd_6" 512)
    (key : MemoryAs s "candidate_vbmm_2" 131072 (fun i => At363.resultWord (i % 1024)))
    (krot : KeyReorder.Rotary s KeyReorder.output) :
    ∃ t, Trace (model M) limits (slice body 371 20) s t ∧
      At391.QueryOrigin t ∧ At391.KeyOrigin t := by
  let a := (At371.evaluate M 49152 s).val
  let b := (At376.evaluate M 196608 a).val
  let c := (At381.evaluate M 18432 b).val
  let t := (At386.evaluate M 18432 c).val
  have ra := At371.evaluate_trace M s
  have rb := At376.evaluate_trace M a
  have rc := At381.evaluate_trace M b
  have rt := At386.evaluate_trace M c
  have qA := query_join M s 49152 (by decide) query qrot
  have kA : KeyReorder.Rotary a KeyReorder.output := fun i => by
    obtain ⟨sign, before⟩ := krot i
    exact ⟨sign, (preserved (model M) KeyReorder.output (256 + i.val) _
      (by decide +kernel) s a ra.ran).trans before⟩
  have kB := key_join M a 196608 (by decide) (keep ra (by decide +kernel) key) kA
  have qB : FirstBF b "candidate_vcat_6" Bool.true := fun g i => by
    obtain ⟨v, before, selected⟩ := qA g i
    exact ⟨v, (preserved (model M) "candidate_vcat_6" (g.val * 192 + i.val) _
      (by decide +kernel) a b rb.ran).trans before, selected⟩
  have kC : FirstBF c "candidate_vcat_7" Bool.false := fun g i => by
    obtain ⟨v, before, selected⟩ := kB g i
    exact ⟨v, (preserved (model M) "candidate_vcat_7" (g.val * 192 + i.val) _
      (by decide +kernel) b c rc.ran).trans before, selected⟩
  have qC := query_cast M b 18432 (by decide) qB
  refine ⟨t, next 371 15 5 (next 371 10 5 (next 371 5 5 ra rb) rc) rt, ?_,
    key_cast M c 18432 (by decide) kC⟩
  constructor
  · intro g
    exact (preserved (model M) "candidate_vto_copy_29" (g.val * 2304) _
      (by decide +kernel) c t rt.ran).trans (qC.first g)
  · intro g j nz
    obtain ⟨sign, before⟩ := qC.later g j nz
    exact ⟨sign, (preserved (model M) "candidate_vto_copy_29" (g.val * 2304 + j.val) _
      (by decide +kernel) c t rt.ran).trans before⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.HeadPacking
