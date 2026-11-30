import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentForward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateForwardJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateSegmentForward (Results)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds


namespace Heads

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_10 : RegionName := "candidate_vbmm_10"
  let candidate_vbmm_12 : RegionName := "candidate_vbmm_12"
  let candidate_vbmm_8 : RegionName := "candidate_vbmm_8"
  let candidate_vcat_9 : RegionName := "candidate_vcat_9"
  triton {
    r103_z = tl.arange($(rows))
    r103_value = tl.where(((r103_z / $(1024)) % $(128)) < $(48), tl.load($(candidate_vbmm_8) + ((((((((r103_z / $(128)) % $(8)) * $(6144)) + ((((r103_z / $(1024)) % $(128)) - $(0)) * $(128)) + (r103_z % $(128))) / $(6144)) % $(8)) * $(6144)) + ((((((r103_z / $(128)) % $(8)) * $(48)) + (((r103_z / $(1024)) % $(128)) - $(0))) % $(48)) * $(128)) + (r103_z % $(128))), dtype=tl.bfloat16), tl.where(((r103_z / $(1024)) % $(128)) < $(64), tl.load($(candidate_vbmm_10) + ((((((((r103_z / $(128)) % $(8)) * $(2048)) + ((((r103_z / $(1024)) % $(128)) - $(48)) * $(128)) + (r103_z % $(128))) / $(2048)) % $(8)) * $(2048)) + ((((((r103_z / $(128)) % $(8)) * $(16)) + (((r103_z / $(1024)) % $(128)) - $(48))) % $(16)) * $(128)) + (r103_z % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vbmm_12) + ((((((((r103_z / $(128)) % $(8)) * $(8192)) + ((((r103_z / $(1024)) % $(128)) - $(64)) * $(128)) + (r103_z % $(128))) / $(8192)) % $(8)) * $(8192)) + ((((((r103_z / $(128)) % $(8)) * $(64)) + (((r103_z / $(1024)) % $(128)) - $(64))) % $(64)) * $(128)) + (r103_z % $(128))), dtype=tl.bfloat16)))
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(candidate_vcat_9) + r103_z, r103_value)
  }

private theorem source :
    (code 131072).surfaceBody = ((body.drop 547).take 5) := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vcat_9") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have cap0 : 49152 ≤ limits "candidate_vbmm_8" := by decide +kernel
  have cap1 : 16384 ≤ limits "candidate_vbmm_10" := by decide +kernel
  have cap2 : 65536 ≤ limits "candidate_vbmm_12" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by omega) cap0
    | exact Nat.lt_of_lt_of_le (by omega) cap1
    | exact Nat.lt_of_lt_of_le (by omega) cap2

abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_9" 131072 (fun _ => bf plus16)

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (x : CandidateSegmentValueRun.Output .first s) (y : CandidateSegmentValueRun.Output .middle s) (z : CandidateSegmentValueRun.Output .last s) :
    MemoryAs (evaluate rest rows s).val "candidate_vcat_9" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_9" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, Nat.sub_zero, canonical_fp32_load]
  change ∀ j, j < 49152 → s.mem "candidate_vbmm_8" j = bf plus16 at x
  change ∀ j, j < 16384 → s.mem "candidate_vbmm_10" j = bf plus16 at y
  change ∀ j, j < 65536 → s.mem "candidate_vbmm_12" j = bf plus16 at z
  split
  · rw [x ((i / 128 % 8 * 6144 + i / 1024 % 128 * 128 + i % 128) / 6144 % 8 * 6144 +
    i / 1024 % 128 % 48 * 128 + i % 128) (by omega), read_bf]
    rfl
  · split
    · rw [y ((i / 128 % 8 * 2048 + (i / 1024 % 128 - 48) * 128 + i % 128) / 2048 % 8 * 2048 +
    (i / 1024 % 128 - 48) % 16 * 128 + i % 128) (by omega), read_bf]
      rfl
    · rw [z ((i / 128 % 8 * 8192 + (i / 1024 % 128 - 64) * 128 + i % 128) / 8192 % 8 * 8192 +
    (i / 1024 % 128 - 64) % 64 * 128 + i % 128) (by omega), read_bf]
      rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (x : CandidateSegmentValueRun.Output .first s) (y : CandidateSegmentValueRun.Output .middle s) (z : CandidateSegmentValueRun.Output .last s) :
    ∃ t, Trace (backend rest) limits ((body.drop 547).take 5) s t ∧ Joined t := by
  let run := evaluate rest 131072 s
  exact ⟨run.val, pin ⟨run.property, safe rest 131072 s (by decide +kernel)⟩ source,
    words rest 131072 s x y z⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end Heads


namespace Normalizers

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_10 : RegionName := "candidate_vcat_10"
  let candidate_vlogsumexp_3 : RegionName := "candidate_vlogsumexp_3"
  let candidate_vlogsumexp_4 : RegionName := "candidate_vlogsumexp_4"
  let candidate_vlogsumexp_5 : RegionName := "candidate_vlogsumexp_5"
  triton {
    r104_z = tl.arange($(rows))
    r104_value = tl.where(((r104_z / $(8)) % $(128)) < $(48), tl.load($(candidate_vlogsumexp_3) + (((r104_z % $(8)) * $(48)) + ((((r104_z / $(8)) % $(128)) - $(0)) % $(48))), dtype=tl.float32), tl.where(((r104_z / $(8)) % $(128)) < $(64), tl.load($(candidate_vlogsumexp_4) + (((r104_z % $(8)) * $(16)) + ((((r104_z / $(8)) % $(128)) - $(48)) % $(16))), dtype=tl.float32), tl.load($(candidate_vlogsumexp_5) + (((r104_z % $(8)) * $(64)) + ((((r104_z / $(8)) % $(128)) - $(64)) % $(64))), dtype=tl.float32)))
    r104_value = r104_value.to(tl.float32)
    r104_value = tl.broadcast_to(r104_value, [$(rows)])
    tl.store($(candidate_vcat_10) + r104_z, r104_value)
  }

private theorem source :
    (code 1024).surfaceBody = ((body.drop 552).take 5) := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vcat_10") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have cap0 : 384 ≤ limits "candidate_vlogsumexp_3" := by decide +kernel
  have cap1 : 128 ≤ limits "candidate_vlogsumexp_4" := by decide +kernel
  have cap2 : 512 ≤ limits "candidate_vlogsumexp_5" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by omega) cap0
    | exact Nat.lt_of_lt_of_le (by omega) cap1
    | exact Nat.lt_of_lt_of_le (by omega) cap2

abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_10" 1024 (fun _ => fp FP.NonAbsorbWideScore.scaledScore)

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (x : ScoreNormalization.Log.Logarithms .first s) (y : ScoreNormalization.Log.Logarithms .middle s) (z : ScoreNormalization.Log.Logarithms .last s) :
    MemoryAs (evaluate rest rows s).val "candidate_vcat_10" rows (fun _ => fp FP.NonAbsorbWideScore.scaledScore) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_10" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, Nat.sub_zero, canonical_fp32_load]
  change ∀ j, j < 384 → s.mem "candidate_vlogsumexp_3" j = fp FP.NonAbsorbWideScore.scaledScore at x
  change ∀ j, j < 128 → s.mem "candidate_vlogsumexp_4" j = fp FP.NonAbsorbWideScore.scaledScore at y
  change ∀ j, j < 512 → s.mem "candidate_vlogsumexp_5" j = fp FP.NonAbsorbWideScore.scaledScore at z
  split
  · rw [x (i % 8 * 48 + i / 8 % 128 % 48) (by omega), read_fp]
    rfl
  · split
    · rw [y (i % 8 * 16 + (i / 8 % 128 - 48) % 16) (by omega), read_fp]
      rfl
    · rw [z (i % 8 * 64 + (i / 8 % 128 - 64) % 64) (by omega), read_fp]
      rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (x : ScoreNormalization.Log.Logarithms .first s) (y : ScoreNormalization.Log.Logarithms .middle s) (z : ScoreNormalization.Log.Logarithms .last s) :
    ∃ t, Trace (backend rest) limits ((body.drop 552).take 5) s t ∧ Joined t := by
  let run := evaluate rest 1024 s
  exact ⟨run.val, pin ⟨run.property, safe rest 1024 s (by decide +kernel)⟩ source,
    words rest 1024 s x y z⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end Normalizers

private theorem layout : (body.drop 547).take 5 ++ (body.drop 552).take 5 = (body.drop 547).take 10 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : Results s) :
    ∃ t, Trace (backend rest) limits ((body.drop 547).take 10) s t ∧
      Heads.Joined t ∧ Normalizers.Joined t := by
  obtain ⟨a, concat, heads⟩ := Heads.execute rest s data.firstOutput data.middleOutput data.lastOutput
  obtain ⟨t, log, normalizers⟩ := Normalizers.execute rest a
    (keep concat (by decide +kernel) data.firstNormalizer) (keep concat (by decide +kernel) data.middleNormalizer)
    (keep concat (by decide +kernel) data.lastNormalizer)
  exact ⟨t, pin (concat.concat log) layout, keep log (by decide +kernel) heads, normalizers⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateForwardJoin
