import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceValueScatter
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceValueAdd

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
  let vadd_8 : RegionName := "vadd_8"
  let vslice_backward : RegionName := "vslice_backward"
  let vslice_backward_3 : RegionName := "vslice_backward_3"
  triton {
    r96_z = tl.arange($(rows))
    r96_value = (tl.load($(vslice_backward) + ((((r96_z / $(1024)) % $(256)) * $(1024)) + (((r96_z / $(128)) % $(8)) * $(128)) + (r96_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3) + ((((r96_z / $(1024)) % $(256)) * $(1024)) + (((r96_z / $(128)) % $(8)) * $(128)) + (r96_z % $(128))), dtype=tl.bfloat16))
    r96_value = r96_value.to(tl.bfloat16)
    r96_value = tl.broadcast_to(r96_value, [$(rows)])
    tl.store($(vadd_8) + r96_z, r96_value)
  }

private theorem source :
    (code 262144).surfaceBody = (Kernels.original.surfaceBody.drop 498).take 5 := rfl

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

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (output : rows ≤ limits "vadd_8")
    (read0 : 262144 ≤ limits "vslice_backward")
    (read1 : 262144 ≤ limits "vslice_backward_3")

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


private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : rows ≤ 262144)
    (input0 : MemoryAs s "vslice_backward" 262144 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_3" 262144 (fun i => bf (SparseReferenceValueScatter.scattered i)))
    : MemoryAs (evaluate rest rows s).val "vadd_8" rows (fun i => bf (SparseReferenceValueScatter.scattered i)) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "vadd_8" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  have indexBound := live.trans_le fits
  have address : i / 1024 % 256 * 1024 + i / 128 % 8 * 128 + i % 128 = i := by omega
  rw [address, input0 _ indexBound, input1 _ indexBound]
  simp only [read_bf]
  change bf (FP.add .ieeeValue plus16 (SparseReferenceValueScatter.scattered i)) = _
  apply congrArg bf
  unfold SparseReferenceValueScatter.scattered
  split
  · unfold SparseOverflowReferenceDots.result
    split
    · unfold SparseOverflowWords.referenceValue SparseOverflowWords.referenceTerm
      rw [local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseValueWords.reference_at_row_one,
        SparseOverflowWords.reference_at_row_two]
      split <;> split <;> decide +kernel
    · decide +kernel
  · decide +kernel

attribute [local irreducible] Kernels.original evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vslice_backward" 262144 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_3" 262144 (fun i => bf (SparseReferenceValueScatter.scattered i)))
    : ∃ t, Trace (model (withBf16Add rest)) limits ((Kernels.original.surfaceBody.drop 498).take 5) s t ∧
        MemoryAs t "vadd_8" 262144 (fun i => bf (SparseReferenceValueScatter.scattered i)) := by
  let t := evaluate rest 262144 s
  have ran : Trace (model (withBf16Add rest)) limits (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 262144 s (Nat.le_refl _) input0 input1⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceValueAdd
