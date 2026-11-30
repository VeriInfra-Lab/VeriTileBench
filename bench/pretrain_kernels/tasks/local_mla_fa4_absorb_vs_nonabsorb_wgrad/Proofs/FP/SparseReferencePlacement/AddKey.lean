import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.AddKey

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
  let vadd_9 : RegionName := "vadd_9"
  let vslice_backward_1 : RegionName := "vslice_backward_1"
  let vslice_backward_3 : RegionName := "vslice_backward_3"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = (tl.load($(vslice_backward_1) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(vadd_9) + r95_z, r95_value)
  }

private theorem source :
    (code 393216).surfaceBody = (Kernels.original.surfaceBody.drop 495).take 5 := rfl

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
    (output : rows ≤ limits "vadd_9")
    (read0 : 393216 ≤ limits "vslice_backward_1")
    (read1 : 393216 ≤ limits "vslice_backward_3")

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


private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input0 : MemoryAs s "vslice_backward_1" 393216 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_3" 393216 (fun _ => bf plus16))
    : MemoryAs (evaluate rest rows s).val "vadd_9" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "vadd_9" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  try rw [input0 _ (by first | omega | split <;> omega), read_bf]
  try rw [input1 _ (by first | omega | split <;> omega), read_bf]
  exact congrArg bf strict_zero.2.2.2.2.2.2.2.1

attribute [local irreducible] Kernels.original evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vslice_backward_1" 393216 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_3" 393216 (fun _ => bf plus16))
    : ∃ t, Trace (model (withBf16Add rest)) limits ((Kernels.original.surfaceBody.drop 495).take 5) s t ∧
        MemoryAs t "vadd_9" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (model (withBf16Add rest)) limits (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 393216 s input0 input1⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.AddKey
