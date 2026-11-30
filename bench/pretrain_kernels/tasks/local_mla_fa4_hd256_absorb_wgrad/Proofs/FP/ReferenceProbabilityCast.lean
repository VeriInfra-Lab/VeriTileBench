import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.WitnessInput
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev target := (Kernels.original.surfaceBody.drop 313).take 5

private def code (rows : Nat) : ComputeKernel :=
  let probabilities : RegionName := "vsoftmax"
  let narrowed : RegionName := "vto_copy_22"
  triton {
    r59_z = tl.arange($(rows))
    r59_value = tl.load($(probabilities) + ((((r59_z / $(131072)) % $(2)) * $(131072)) + (((r59_z / $(16384)) % $(8)) * $(16384)) + (((r59_z / $(128)) % $(128)) * $(128)) + (r59_z % $(128))), dtype=tl.float32)
    r59_value = r59_value.to(tl.bfloat16)
    r59_value = tl.broadcast_to(r59_value, [$(rows)])
    tl.store($(narrowed) + r59_z, r59_value)
  }

private theorem code_exact : (code 262144).surfaceBody = target := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (readFit : 262144 ≤ limits "vsoftmax") (writeFit : rows ≤ limits "vto_copy_22") :
    Safety.traceSafeList (arithmetic rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first | exact live.trans_le writeFit | exact Nat.lt_of_lt_of_le (by omega) readFit

private theorem cast_word (rest : Algebra Word) (precision : Option ComputeDType) (s : State Word) (i : Nat) (inside : i < 262144)
    (known : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    Cell.mk .bf16 ((arithmetic rest).cast precision .real .bf16 ((s.mem "vsoftmax" i).read .real)) =
      bf (FP.Value.qNaN .bf16) := by
  rw [known i inside, read_fp]
  exact congrArg bf (show FP.cast .bf16 .ieeeValue nan32 = FP.Value.qNaN .bf16 by decide +kernel)

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    MemoryAs (evaluate rest rows s).val "vto_copy_22" rows (fun _ => bf (FP.Value.qNaN .bf16)) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "vto_copy_22" _ _ i live]
  exact cast_word rest _ s _ (by omega) input

attribute [local irreducible] Kernels.original evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) limits target s t ∧
      MemoryAs t "vto_copy_22" 262144 (fun _ => bf (FP.Value.qNaN .bf16)) := by
  let t := evaluate rest 262144 s
  have ran : Trace (arithmetic rest) limits (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran code_exact, words rest 262144 s input⟩

#axiomsClean code_exact
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast
