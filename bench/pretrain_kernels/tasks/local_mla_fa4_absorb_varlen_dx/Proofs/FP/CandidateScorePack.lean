import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateScorePack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

/-- Every score row has its sole nonzero word at channel zero. The rotation may
    determine the sign of zero in the other channels. -/
def ScoreWords (s : State Word) (r : RegionName) (query : Bool) : Prop :=
  ∀ i, i < 196608 → ∃ v : FP.Value .bf16, s.mem r i = bf v ∧
    if i % 192 = 0 then v = headLane query Bool.true else ∃ sign : Bool, v = FP.Value.zero .bf16 sign

private theorem active (query : Bool) (i j : Nat)
    (index : i % 192 = j % 192) :
    let v := headLane query (decide (j % 192 = 0))
    if i % 192 = 0 then v = headLane query Bool.true else ∃ sign : Bool, v = FP.Value.zero .bf16 sign := by
  dsimp only
  rw [index]
  split
  · rename_i yes
    rw [decide_eq_true yes]
  · rename_i no
    rw [decide_eq_false no]
    cases query <;> exact ⟨Bool.false, by decide +kernel⟩

#axiomsClean active


namespace Query

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_4 : RegionName := "candidate_vcat_4"
  let candidate_vcat_7 : RegionName := "candidate_vcat_7"
  let candidate_vmm_1 : RegionName := "candidate_vmm_1"
  triton {
    r65_z = tl.arange($(rows))
    r65_value = tl.where((r65_z % $(192)) < $(128), tl.load($(candidate_vmm_1) + ((((((((r65_z / $(1536)) % $(128)) * $(1024)) + (((r65_z / $(192)) % $(8)) * $(128)) + ((r65_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r65_z / $(1536)) % $(128)) * $(1024)) + (((r65_z / $(192)) % $(8)) * $(128)) + ((r65_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r65_z / $(1536)) % $(128)) * $(1024)) + (((r65_z / $(192)) % $(8)) * $(128)) + ((r65_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_4) + ((((((((r65_z / $(1536)) % $(128)) * $(512)) + (((r65_z / $(192)) % $(8)) * $(64)) + ((r65_z % $(192)) - $(128))) / $(64)) % $(8)) * $(8192)) + (((((((r65_z / $(1536)) % $(128)) * $(512)) + (((r65_z / $(192)) % $(8)) * $(64)) + ((r65_z % $(192)) - $(128))) / $(512)) % $(128)) * $(64)) + (((((r65_z / $(1536)) % $(128)) * $(512)) + (((r65_z / $(192)) % $(8)) * $(64)) + ((r65_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r65_value = r65_value.to(tl.bfloat16)
    r65_value = tl.broadcast_to(r65_value, [$(rows)])
    tl.store($(candidate_vcat_7) + r65_z, r65_value)
  }

theorem source :
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 336).take 5 := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vcat_7") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have left : 196608 ≤ limits "candidate_vmm_1" := by decide +kernel
  have right : 65536 ≤ limits "candidate_vcat_4" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro j
    have hj := j.isLt
    first
    | exact hj.trans_le fit
    | exact Nat.lt_of_lt_of_le (by omega) left
    | exact Nat.lt_of_lt_of_le (by omega) right

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 196608 ≤ rows)
    (raw : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotated : ZeroMemory s "candidate_vcat_4" 65536) :
    ScoreWords (evaluate rest rows s).val "candidate_vcat_7" Bool.true := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_7" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
    ofFloat, toFloat, Fin.val_mk, Nat.sub_zero, canonical_fp32_load]
  split
  · rename_i lane
    let flat := i / 1536 % 128 * 1024 + i / 192 % 8 * 128 + i % 192
    let j := flat / 1024 % 128 * 1536 + flat / 128 % 8 * 192 + flat % 128
    have inner : i % 192 < 128 := by simpa using lane
    have observed := raw j (by dsimp [j, flat]; omega)
    have channel : i % 192 = j % 192 := by dsimp [j, flat]; omega
    refine ⟨headLane Bool.true (decide (j % 192 = 0)), ?_, active Bool.true i j channel⟩
    rw [observed, read_bf]
    rfl
  · rename_i lane
    have live : ¬ i % 192 < 128 := by simpa using lane
    have nonzero : i % 192 ≠ 0 := by omega
    let j := (i / 1536 % 128 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) / 64 % 8 * 8192 + (i / 1536 % 128 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) / 512 % 128 * 64 + (i / 1536 % 128 * 512 + i / 192 % 8 * 64 + (i % 192 - 128)) % 64
    obtain ⟨sign, result⟩ := rotated j (by dsimp [j]; omega)
    refine ⟨FP.Value.zero .bf16 sign, ?_, ?_⟩
    · rw [result, read_bf]
      rfl
    · rw [if_neg nonzero]
      exact ⟨sign, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotated : ZeroMemory s "candidate_vcat_4" 65536) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop 336).take 5) s t ∧
      ScoreWords t "candidate_vcat_7" Bool.true := by
  let run := evaluate rest 196608 s
  exact ⟨run.val, pin ⟨run.property, safe rest 196608 s (by decide +kernel)⟩ source,
    words rest 196608 s (by decide) raw rotated⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end Query


namespace Key

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_5 : RegionName := "candidate_vbmm_5"
  let candidate_vcat_5 : RegionName := "candidate_vcat_5"
  let candidate_vcat_8 : RegionName := "candidate_vcat_8"
  triton {
    r66_z = tl.arange($(rows))
    r66_value = tl.where((r66_z % $(192)) < $(128), tl.load($(candidate_vbmm_5) + ((((((((r66_z / $(1536)) % $(128)) * $(1024)) + (((r66_z / $(192)) % $(8)) * $(128)) + ((r66_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1024)) + (((((((r66_z / $(1536)) % $(128)) * $(1024)) + (((r66_z / $(192)) % $(8)) * $(128)) + ((r66_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r66_z / $(1536)) % $(128)) * $(1024)) + (((r66_z / $(192)) % $(8)) * $(128)) + ((r66_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_5) + ((((((((r66_z / $(1536)) % $(128)) * $(64)) + ((r66_z % $(192)) - $(128))) / $(64)) % $(128)) * $(64)) + (((((r66_z / $(1536)) % $(128)) * $(64)) + ((r66_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r66_value = r66_value.to(tl.bfloat16)
    r66_value = tl.broadcast_to(r66_value, [$(rows)])
    tl.store($(candidate_vcat_8) + r66_z, r66_value)
  }

theorem source :
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 341).take 5 := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vcat_8") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have left : 131072 ≤ limits "candidate_vbmm_5" := by decide +kernel
  have right : 8192 ≤ limits "candidate_vcat_5" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro j
    have hj := j.isLt
    first
    | exact hj.trans_le fit
    | exact Nat.lt_of_lt_of_le (by omega) left
    | exact Nat.lt_of_lt_of_le (by omega) right

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 196608 ≤ rows)
    (raw : MemoryAs s "candidate_vbmm_5" 131072 (fun i => CandidateKeyValue.Key.outputWord (i % 1024)))
    (rotated : ZeroMemory s "candidate_vcat_5" 8192) :
    ScoreWords (evaluate rest rows s).val "candidate_vcat_8" Bool.false := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_8" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
    ofFloat, toFloat, Fin.val_mk, Nat.sub_zero, canonical_fp32_load]
  split
  · rename_i lane
    let flat := i / 1536 % 128 * 1024 + i / 192 % 8 * 128 + i % 192
    let j := flat / 1024 % 128 * 1024 + flat / 128 % 8 * 128 + flat % 128
    have inner : i % 192 < 128 := by simpa using lane
    have observed := raw j (by dsimp [j, flat]; omega)
    have selected : j % 1024 % 128 = 0 ↔ i % 192 = 0 := by dsimp [j, flat]; omega
    refine ⟨headLane Bool.false (decide (j % 1024 % 128 = 0)), ?_, ?_⟩
    · change s.mem "candidate_vbmm_5" j =
        bf (headLane Bool.false (decide (j % 1024 % 128 = 0))) at observed
      rw [observed, read_bf]
      rfl
    · have bit : decide (j % 1024 % 128 = 0) = decide (i % 192 = 0) := by
        by_cases origin : i % 192 = 0
        · rw [decide_eq_true (selected.mpr origin), decide_eq_true origin]
        · rw [decide_eq_false (fun h => origin (selected.mp h)), decide_eq_false origin]
      rw [bit]
      exact active Bool.false i i rfl
  · rename_i lane
    have live : ¬ i % 192 < 128 := by simpa using lane
    have nonzero : i % 192 ≠ 0 := by omega
    let j := (i / 1536 % 128 * 64 + (i % 192 - 128)) / 64 % 128 * 64 + (i % 192 - 128) % 64
    obtain ⟨sign, result⟩ := rotated j (by dsimp [j]; omega)
    refine ⟨FP.Value.zero .bf16 sign, ?_, ?_⟩
    · rw [result, read_bf]
      rfl
    · rw [if_neg nonzero]
      exact ⟨sign, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "candidate_vbmm_5" 131072 (fun i => CandidateKeyValue.Key.outputWord (i % 1024)))
    (rotated : ZeroMemory s "candidate_vcat_5" 8192) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop 341).take 5) s t ∧
      ScoreWords t "candidate_vcat_8" Bool.false := by
  let run := evaluate rest 196608 s
  exact ⟨run.val, pin ⟨run.property, safe rest 196608 s (by decide +kernel)⟩ source,
    words rest 196608 s (by decide) raw rotated⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateScorePack
