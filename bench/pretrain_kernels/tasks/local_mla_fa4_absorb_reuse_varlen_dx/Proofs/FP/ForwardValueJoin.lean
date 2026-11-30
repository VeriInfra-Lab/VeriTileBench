import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardValue
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private def code (rows : Nat) : ComputeKernel :=
  let first : RegionName := "candidate_vmm_4"
  let middle : RegionName := "candidate_vmm_6"
  let last : RegionName := "candidate_vmm_8"
  let out : RegionName := "candidate_vcat_6"
  triton {
    r111_z = tl.arange($(rows))
    r111_value = tl.where(((r111_z / $(4096)) % $(128)) < $(48), tl.load($(first) + (((((((r111_z / $(512)) % $(8)) * $(48)) + (((r111_z / $(4096)) % $(128)) - $(0))) % $(384)) * $(512)) + (r111_z % $(512))), dtype=tl.bfloat16), tl.where(((r111_z / $(4096)) % $(128)) < $(64), tl.load($(middle) + (((((((r111_z / $(512)) % $(8)) * $(16)) + (((r111_z / $(4096)) % $(128)) - $(48))) % $(128)) * $(512)) + (r111_z % $(512))), dtype=tl.bfloat16), tl.load($(last) + (((((((r111_z / $(512)) % $(8)) * $(64)) + (((r111_z / $(4096)) % $(128)) - $(64))) % $(512)) * $(512)) + (r111_z % $(512))), dtype=tl.bfloat16)))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(out) + r111_z, r111_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 606).take 5

private theorem source : (code 524288).surfaceBody = chunk := rfl

private def runJoin (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vcat_6") :
    Safety.traceSafeList (backend rest) limits (code rows).surfaceBody s := by
  have left : 196608 ≤ limits "candidate_vmm_4" := by decide +kernel
  have center : 65536 ≤ limits "candidate_vmm_6" := by decide +kernel
  have right : 262144 ≤ limits "candidate_vmm_8" := by decide +kernel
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
    | exact Nat.lt_of_lt_of_le (by omega) left
    | exact Nat.lt_of_lt_of_le (by omega) center
    | exact Nat.lt_of_lt_of_le (by omega) right

private def PackedRows (rows : Nat) (s : State Word) : Prop :=
  ∀ off, off < rows → ∃ (seg : Segment) (row : Fin (width seg)),
    s.mem "candidate_vcat_6" off = bf (ForwardValueWords.word row)

abbrev Packed := PackedRows 524288

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (a : ForwardValue.Results .first s)
    (b : ForwardValue.Results .middle s) (c : ForwardValue.Results .last s) :
    PackedRows rows (runJoin rest rows s).val := by
  intro i live
  let p := (i / 512 % 8 * 48 + i / 4096 % 128) % 384 * 512 + i % 512
  let q := (i / 512 % 8 * 16 + (i / 4096 % 128 - 48)) % 128 * 512 + i % 512
  let r := (i / 512 % 8 * 64 + (i / 4096 % 128 - 64)) % 512 * 512 + i % 512
  have ab : p < ForwardValue.size .first := by dsimp [p, ForwardValue.size, width]; omega
  have bb : q < ForwardValue.size .middle := by dsimp [q, ForwardValue.size, width]; omega
  have cb : r < ForwardValue.size .last := by dsimp [r, ForwardValue.size, width]; omega
  by_cases first : i / 4096 % 128 < 48
  · refine ⟨.first, ForwardValue.localRow .first p, ?_⟩
    simp only [runJoin]
    rw [dense_at rows "candidate_vcat_6" _ _ i live]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, Nat.sub_zero, if_pos first]
    have read := a p ab
    change s.mem "candidate_vmm_4" p = _ at read
    rw [read, read_bf]
    rfl
  · by_cases middle : i / 4096 % 128 < 64
    · refine ⟨.middle, ForwardValue.localRow .middle q, ?_⟩
      simp only [runJoin]
      rw [dense_at rows "candidate_vcat_6" _ _ i live]
      simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
        integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
        Fin.val_mk, Nat.sub_zero, if_neg first, if_pos middle]
      have read := b q bb
      change s.mem "candidate_vmm_6" q = _ at read
      rw [read, read_bf]
      rfl
    · refine ⟨.last, ForwardValue.localRow .last r, ?_⟩
      simp only [runJoin]
      rw [dense_at rows "candidate_vcat_6" _ _ i live]
      simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
        integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
        Fin.val_mk, Nat.sub_zero, if_neg first, if_neg middle]
      have read := c r cb
      change s.mem "candidate_vmm_8" r = _ at read
      rw [read, read_bf]
      rfl

attribute [local irreducible] runJoin Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (a : ForwardValue.Results .first s)
    (b : ForwardValue.Results .middle s) (c : ForwardValue.Results .last s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Packed t := by
  let t := runJoin rest 524288 s
  exact ⟨t.val, pin ⟨t.property, safe rest 524288 s (by decide +kernel)⟩ source, words rest 524288 s a b c⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueJoin
