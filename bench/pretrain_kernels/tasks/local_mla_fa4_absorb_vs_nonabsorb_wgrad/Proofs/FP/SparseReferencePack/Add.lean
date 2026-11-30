import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterValueEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePack.Add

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
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private def code (rows : Nat) : ComputeKernel :=
  let vslice_backward_4 : RegionName := "vslice_backward_4"
  let vadd_10 : RegionName := "vadd_10"
  let vslice_backward_5 : RegionName := "vslice_backward_5"
  triton {
    r100_z = tl.arange($(rows))
    r100_value = (tl.load($(vslice_backward_4) + ((((r100_z / $(131072)) % $(8)) * $(131072)) + (((r100_z / $(512)) % $(256)) * $(512)) + (r100_z % $(512))), dtype=tl.bfloat16) + tl.load($(vslice_backward_5) + ((((r100_z / $(131072)) % $(8)) * $(131072)) + (((r100_z / $(512)) % $(256)) * $(512)) + (r100_z % $(512))), dtype=tl.bfloat16))
    r100_value = r100_value.to(tl.bfloat16)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(vadd_10) + r100_z, r100_value)
  }

set_option pp.deepTerms.threshold 15 in
set_option maxHeartbeats 620000 in
private theorem source :
    (code 1048576).surfaceBody = (Kernels.original.surfaceBody.drop 518).take 5 := rfl

set_option pp.deepTerms.threshold 15 in
set_option maxHeartbeats 620000 in
private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model (withBf16Add rest)) (code rows).surfaceBody s = some t} := by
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
    (output : rows ≤ limits "vadd_10")
    (read0 : 1048576 ≤ limits "vslice_backward_4")
    (read1 : 1048576 ≤ limits "vslice_backward_5")

    : Safety.traceSafeList (model (withBf16Add rest)) limits (code rows).surfaceBody s := by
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega) read1


private def address (i : Nat) : Nat :=
  i / 131072 % 8 * 131072 + i / 512 % 256 * 512 + i % 512

private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Nat) (live : i < rows)
    (right : s.mem "vslice_backward_4" (address i) = bf (FP.Value.ofBits .bf16 0x3f81))
    (left : s.mem "vslice_backward_5" (address i) = bf plus16) :
    (evaluate rest rows s).val.mem "vadd_10" i = bf (FP.Value.ofBits .bf16 0x3f81) := by
  simp only [evaluate]
  rw [dense_at rows "vadd_10" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  dsimp only [address] at right left
  rw [right, left]
  simp only [read_bf]
  apply congrArg bf
  decide +kernel

attribute [local irreducible] evaluate in
private theorem executeAt (rest : Algebra Word) (s : State Word) (rows i : Nat) (live : i < rows)
    (writes : rows ≤ limits "vadd_10") (right : s.mem "vslice_backward_4" (address i) = bf (FP.Value.ofBits .bf16 0x3f81))
    (left : s.mem "vslice_backward_5" (address i) = bf plus16)
    (reads : 1048576 ≤ limits "vslice_backward_4") (readsOther : 1048576 ≤ limits "vslice_backward_5") :
    ∃ t, Trace (model (withBf16Add rest)) limits (code rows).surfaceBody s t ∧
      t.mem "vadd_10" i = bf (FP.Value.ofBits .bf16 0x3f81) := by
  let t := evaluate rest rows s
  have ran : Trace (model (withBf16Add rest)) limits (code rows).surfaceBody s t.val :=
    ⟨t.property, safe rest rows s writes reads readsOther⟩
  exact ⟨t.val, ran, word rest rows s i live right left⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (right : s.mem "vslice_backward_4" 65536 = bf (FP.Value.ofBits .bf16 0x3f81))
    (left : s.mem "vslice_backward_5" 65536 = bf plus16) :
    ∃ t, Trace (model (withBf16Add rest)) limits ((Kernels.original.surfaceBody.drop 518).take 5) s t ∧
      t.mem "vadd_10" 65536 = bf (FP.Value.ofBits .bf16 0x3f81) := by
  obtain ⟨t, ran, observed⟩ := executeAt rest s 1048576 65536 (by decide) (by decide +kernel) right left (by decide +kernel) (by decide +kernel)
  exact ⟨t, pin ran source, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePack.Add
