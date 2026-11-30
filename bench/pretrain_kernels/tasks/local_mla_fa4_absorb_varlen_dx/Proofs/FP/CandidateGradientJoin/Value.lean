import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientJoinWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.NarrowValue
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open GradientPoint

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds



namespace Value

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_61 : RegionName := "candidate_vto_copy_61"
  let candidate_vto_copy_69 : RegionName := "candidate_vto_copy_69"
  let candidate_vto_copy_53 : RegionName := "candidate_vto_copy_53"
  let candidate_vcat_13 : RegionName := "candidate_vcat_13"
  triton {
    r185_z = tl.arange($(rows))
    r185_value = tl.where(((r185_z / $(1024)) % $(128)) < $(48), tl.load($(candidate_vto_copy_53) + ((((((r185_z / $(1024)) % $(128)) - $(0)) % $(48)) * $(1024)) + (((r185_z / $(128)) % $(8)) * $(128)) + (r185_z % $(128))), dtype=tl.bfloat16), tl.where(((r185_z / $(1024)) % $(128)) < $(64), tl.load($(candidate_vto_copy_61) + ((((((r185_z / $(1024)) % $(128)) - $(48)) % $(16)) * $(1024)) + (((r185_z / $(128)) % $(8)) * $(128)) + (r185_z % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vto_copy_69) + ((((((r185_z / $(1024)) % $(128)) - $(64)) % $(64)) * $(1024)) + (((r185_z / $(128)) % $(8)) * $(128)) + (r185_z % $(128))), dtype=tl.bfloat16)))
    r185_value = r185_value.to(tl.bfloat16)
    r185_value = tl.broadcast_to(r185_value, [$(rows)])
    tl.store($(candidate_vcat_13) + r185_z, r185_value)
  }

private theorem source :
    (code 131072).surfaceBody = ((body.drop 936).take 5) := rfl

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
    (fit : rows ≤ limits "candidate_vcat_13") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have cap0 : 49152 ≤ limits "candidate_vto_copy_53" := by decide +kernel
  have cap1 : 16384 ≤ limits "candidate_vto_copy_61" := by decide +kernel
  have cap2 : 65536 ≤ limits "candidate_vto_copy_69" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (x : NarrowValue.Output .first s) (y : NarrowValue.Output .middle s) (z : NarrowValue.Output .last s) :
    MemoryAs (evaluate rest rows s).val "candidate_vcat_13" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_13" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, Nat.sub_zero, canonical_fp32_load]
  change ∀ j, j < 49152 → s.mem "candidate_vto_copy_53" j = bf plus16 at x
  change ∀ j, j < 16384 → s.mem "candidate_vto_copy_61" j = bf plus16 at y
  change ∀ j, j < 65536 → s.mem "candidate_vto_copy_69" j = bf plus16 at z
  split
  · rw [x (i / 1024 % 128 % 48 * 1024 + i / 128 % 8 * 128 + i % 128) (by omega), read_bf]
    rfl
  · split
    · rw [y ((i / 1024 % 128 - 48) % 16 * 1024 + i / 128 % 8 * 128 + i % 128) (by omega), read_bf]
      rfl
    · rw [z ((i / 1024 % 128 - 64) % 64 * 1024 + i / 128 % 8 * 128 + i % 128) (by omega), read_bf]
      rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (x : NarrowValue.Output .first s) (y : NarrowValue.Output .middle s) (z : NarrowValue.Output .last s) :
    ∃ t, Trace (backend rest) limits ((body.drop 936).take 5) s t ∧ Joined t := by
  let run := evaluate rest 131072 s
  exact ⟨run.val, pin ⟨run.property, safe rest 131072 s (by decide +kernel)⟩ source,
    words rest 131072 s x y z⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin
