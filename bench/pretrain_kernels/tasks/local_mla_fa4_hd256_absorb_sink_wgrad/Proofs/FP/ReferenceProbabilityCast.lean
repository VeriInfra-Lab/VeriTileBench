import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilityCast

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev target := (Kernels.original.surfaceBody.drop 328).take 5

private def code (rows : Nat) : ComputeKernel :=
  let probabilities : RegionName := "vsoftmax"
  let narrowed : RegionName := "vto_copy_24"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = tl.load($(probabilities) + ((((r62_z / $(132096)) % $(2)) * $(132096)) + (((r62_z / $(16512)) % $(8)) * $(16512)) + (((r62_z / $(129)) % $(128)) * $(129)) + (r62_z % $(129))), dtype=tl.float32)
    r62_value = r62_value.to(tl.bfloat16)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(narrowed) + r62_z, r62_value)
  }

private theorem code_exact : (code 264192).surfaceBody = target := rfl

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
    (readFit : 264192 ≤ limits "vsoftmax") (writeFit : rows ≤ limits "vto_copy_24") :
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

private theorem cast_word (rest : Algebra Word) (precision : Option ComputeDType) (s : State Word) (i : Nat) (inside : i < 264192)
    (known : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    Cell.mk .bf16 ((arithmetic rest).cast precision .real .bf16 ((s.mem "vsoftmax" i).read .real)) =
      bf (FP.Value.qNaN .bf16) := by
  rw [known i inside, read_fp]
  exact congrArg bf (show FP.cast .bf16 .ieeeValue nan32 = FP.Value.qNaN .bf16 by decide +kernel)

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    MemoryAs (evaluate rest rows s).val "vto_copy_24" rows (fun _ => bf (FP.Value.qNaN .bf16)) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "vto_copy_24" _ _ i live]
  exact cast_word rest _ s _ (by omega) input

attribute [local irreducible] Kernels.original evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) limits target s t ∧
      MemoryAs t "vto_copy_24" 264192 (fun _ => bf (FP.Value.qNaN .bf16)) := by
  let t := evaluate rest 264192 s
  have ran : Trace (arithmetic rest) limits (code 264192).surfaceBody s t.val :=
    ⟨t.property, safe rest 264192 s (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran code_exact, words rest 264192 s input⟩

#axiomsClean code_exact
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilityCast
