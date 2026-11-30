import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterValueEarlier

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_bf read_fp canonical_fp32_load inverse16 mapped_literals strict_zero witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private def code (rows : Nat) : ComputeKernel :=
  let vbmm_9 : RegionName := "vbmm_9"
  let vslice_backward_2 : RegionName := "vslice_backward_2"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(((((r91_z / $(1024)) % $(256)) >= $(0)) & (((r91_z / $(1024)) % $(256)) < $(128)) & ((((r91_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vbmm_9) + ((((((((r91_z / $(128)) % $(8)) * $(16384)) + ((((r91_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r91_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r91_z / $(128)) % $(8)) * $(128)) + (((r91_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r91_value = r91_value.to(tl.bfloat16)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(vslice_backward_2) + r91_z, r91_value)
  }

private theorem source :
    (code 262144).surfaceBody = (Kernels.original.surfaceBody.drop 475).take 5 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod,
    integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, canonical_fp32_load]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (output : rows ≤ limits "vslice_backward_2")
    (read0 : 131072 ≤ limits "vbmm_9")

    : Safety.traceSafeList (model rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod,
    integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, canonical_fp32_load,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega) read0


def scattered (i : Nat) : FP.Value .bf16 :=
  if i = 0 ∨ i = 1024 then SparseReferenceValueDots.result .earlier 0 else plus16

private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 262144)
    (input0 : MemoryAs s "vbmm_9" 131072 (fun i => bf (SparseReferenceValueDots.result .earlier i)))
    : MemoryAs (evaluate rest rows s).val "vslice_backward_2" rows (fun i => bf (scattered i)) := by
  intro i live
  have indexBound := live.trans_le fits
  have fillWord (p : Option ComputeDType) : (model rest).literal p .real 0.0 = store32 zero32 :=
    (mapped_literals (rest) p).2.2.2.2.2.2.2.2.2
  simp only [evaluate]
  rw [dense_at rows "vslice_backward_2" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  split
  · rename_i selected
    have fit : i / 128 % 8 * 16384 + i / 1024 % 256 % 128 * 128 + i % 128 < 131072 := by omega
    have addressRead := input0 _ fit
    have atI : i / 1024 % 256 < 128 := by
      first | omega | simp_all | simp_all [Int.tmod_def]
    have exactIndex : ((i / 128 % 8 * 16384 + i / 1024 % 256 % 128 * 128 + i % 128 = 0) ∨
        (i / 128 % 8 * 16384 + i / 1024 % 256 % 128 * 128 + i % 128 = 128)) ↔ (i = 0 ∨ i = 1024) := by
      omega
    have head : ((i / 128 % 8 * 16384 + i / 1024 % 256 * 128 + i % 128) / 16384 % 8) =
        i / 128 % 8 := by
      have rem : i / 1024 % 256 * 128 + i % 128 < 16384 := by omega
      rw [Nat.add_assoc, Nat.mul_comm (i / 128 % 8) 16384, Nat.mul_add_div (by decide), Nat.div_eq_of_lt rem, Nat.add_zero, Nat.mod_mod]
    have row : i / 1024 % 128 = i / 1024 % 256 % 128 := by omega
    rw [head, row]
    rw [addressRead]
    unfold scattered SparseReferenceValueDots.result
    simp only [exactIndex, if_pos (show (0 : Nat) = 0 ∨ (0 : Nat) = 128 by decide)]
    split <;> rfl
  · rename_i outside
    have inactive : ¬ (i = 0 ∨ i = 1024) := by
      intro h
      rcases h with rfl | rfl <;> exact outside (by decide)
    rw [fillWord, scattered, if_neg inactive]
    exact congrArg bf strict_zero.2.2.2.2.2.2.1

attribute [local irreducible] Kernels.original evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vbmm_9" 131072 (fun i => bf (SparseReferenceValueDots.result .earlier i)))
    : ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 475).take 5) s t ∧
        MemoryAs t "vslice_backward_2" 262144 (fun i => bf (scattered i)) := by
  let t := evaluate rest 262144 s
  have ran : Trace (model rest) limits (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s (by decide +kernel)
    (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 262144 s (Nat.le_refl _) input0⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterValueEarlier
