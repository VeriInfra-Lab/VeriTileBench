import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePack.Key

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
  let vbmm_13 : RegionName := "vbmm_13"
  let vslice_backward_5 : RegionName := "vslice_backward_5"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = tl.where(((((r99_z / $(512)) % $(256)) >= $(0)) & (((r99_z / $(512)) % $(256)) < $(128)) & ((((r99_z / $(512)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vbmm_13) + (((r99_z % $(512)) * $(1024)) + (((((((r99_z / $(131072)) % $(8)) * $(65536)) + ((((r99_z / $(512)) % $(256)) - $(0)) * $(512)) + (r99_z % $(512))) / $(65536)) % $(8)) * $(128)) + (((((r99_z / $(131072)) % $(8)) * $(128)) + (((r99_z / $(512)) % $(256)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(vslice_backward_5) + r99_z, r99_value)
  }

set_option pp.deepTerms.threshold 15 in
set_option maxHeartbeats 620000 in
private theorem source :
    (code 1048576).surfaceBody = (Kernels.original.surfaceBody.drop 513).take 5 := rfl

set_option pp.deepTerms.threshold 15 in
set_option maxHeartbeats 620000 in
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

set_option pp.deepTerms.threshold 15 in
set_option maxHeartbeats 620000 in
private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (output : rows ≤ limits "vslice_backward_5")
    (read0 : 524288 ≤ limits "vbmm_13")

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


private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Nat) (live : i < rows)
    (masked : 128 ≤ i / 512 % 256) :
    (evaluate rest rows s).val.mem "vslice_backward_5" i = bf plus16 := by
  simp only [evaluate]
  rw [dense_at rows "vslice_backward_5" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  have fill (prec : Option ComputeDType) : (model rest).literal prec .real 0.0 = store32 zero32 :=
    (mapped_literals rest prec).2.2.2.2.2.2.2.2.2
  split
  · rename_i active
    have outside := Nat.not_lt_of_ge masked
    first
    | exact (outside active.1.2).elim
    | exact (outside active.1).elim
    | exact (outside active.2.1).elim
    | exact (outside active.2).elim
    | have h := active
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  · rw [fill]
    exact congrArg bf strict_zero.2.2.2.2.2.2.1

attribute [local irreducible] evaluate in
private theorem executeAt (rest : Algebra Word) (s : State Word) (rows i : Nat) (live : i < rows)
    (writes : rows ≤ limits "vslice_backward_5") (masked : 128 ≤ i / 512 % 256)
    (reads : 524288 ≤ limits "vbmm_13") :
    ∃ t, Trace (model rest) limits (code rows).surfaceBody s t ∧
      t.mem "vslice_backward_5" i = bf plus16 := by
  let t := evaluate rest rows s
  have ran : Trace (model rest) limits (code rows).surfaceBody s t.val :=
    ⟨t.property, safe rest rows s writes reads⟩
  exact ⟨t.val, ran, word rest rows s i live masked⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)  :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 513).take 5) s t ∧
      t.mem "vslice_backward_5" 65536 = bf plus16 := by
  obtain ⟨t, ran, observed⟩ := executeAt rest s 1048576 65536 (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  exact ⟨t, pin ran source, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePack.Key
