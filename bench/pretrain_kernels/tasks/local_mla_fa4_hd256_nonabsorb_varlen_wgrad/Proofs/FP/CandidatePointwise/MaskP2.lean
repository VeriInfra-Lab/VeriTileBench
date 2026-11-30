import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.MaskP2

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_bf read_fp canonical_fp32_load inverse16 mapped_literals strict_zero witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vgt : RegionName := "candidate_vgt"
  let candidate_vmasked_fill_5 : RegionName := "candidate_vmasked_fill_5"
  let candidate_vsoftmax_backward_data_2 : RegionName := "candidate_vsoftmax_backward_data_2"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.where(tl.load($(candidate_vgt) + ((((r123_z / $(48)) % $(48)) * $(48)) + (r123_z % $(48))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_2) + ((((r123_z / $(2304)) % $(8)) * $(2304)) + (((r123_z / $(48)) % $(48)) * $(48)) + (r123_z % $(48))), dtype=tl.float32))
    r123_value = r123_value.to(tl.float32)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_5) + r123_z, r123_value)
  }

private theorem source :
    (code 18432).surfaceBody = (Kernels.candidate.surfaceBody.drop 639).take 5 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend (withBf16Add rest)) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod,
    integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, canonical_fp32_load]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (output : rows ≤ limits "candidate_vmasked_fill_5")
    (read0 : 18432 ≤ limits "candidate_vsoftmax_backward_data_2")
    (mask : 2304 ≤ limits "candidate_vgt")
    : Safety.traceSafeList (backend (withBf16Add rest)) limits (code rows).surfaceBody s := by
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
    | exact Nat.lt_of_lt_of_le (by omega) mask

private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input0 : MemoryAs s "candidate_vsoftmax_backward_data_2" 18432 (fun _ => fp zero32))
    : MemoryAs (evaluate rest rows s).val "candidate_vmasked_fill_5" rows (fun _ => fp zero32) := by
  intro i live
  have fillWord (p : Option ComputeDType) : (backend (withBf16Add rest)).literal p .real 0.0 = store32 zero32 :=
    (mapped_literals (primitive (withBf16Add rest)) p).2.2.2.2.2.2.2.2.2
  simp only [evaluate]
  rw [dense_at rows "candidate_vmasked_fill_5" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  split
  all_goals
    first
    | rw [fillWord]; rfl
    | rw [input0 _ (by first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega)]; rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vsoftmax_backward_data_2" 18432 (fun _ => fp zero32))
    : ∃ t, Trace (backend (withBf16Add rest)) limits ((Kernels.candidate.surfaceBody.drop 639).take 5) s t ∧
        MemoryAs t "candidate_vmasked_fill_5" 18432 (fun _ => fp zero32) := by
  let t := evaluate rest 18432 s
  have ran : Trace (backend (withBf16Add rest)) limits (code 18432).surfaceBody s t.val :=
    ⟨t.property, safe rest 18432 s (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 18432 s input0⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.MaskP2
