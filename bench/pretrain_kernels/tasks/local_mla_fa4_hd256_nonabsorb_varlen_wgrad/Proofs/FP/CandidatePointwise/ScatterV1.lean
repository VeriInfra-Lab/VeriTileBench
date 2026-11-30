import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.ScatterV1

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
  let candidate_vbmm_11 : RegionName := "candidate_vbmm_11"
  let candidate_vslice_backward_2 : RegionName := "candidate_vslice_backward_2"
  triton {
    r114_z = tl.arange($(rows))
    r114_value = tl.where(((((r114_z / $(2048)) % $(128)) >= $(48)) & (((r114_z / $(2048)) % $(128)) < $(64)) & ((((r114_z / $(2048)) % $(128)) - $(48)) % $(1) == $(0))), tl.load($(candidate_vbmm_11) + ((((((((r114_z / $(256)) % $(8)) * $(4096)) + ((((r114_z / $(2048)) % $(128)) - $(48)) * $(256)) + (r114_z % $(256))) / $(4096)) % $(8)) * $(4096)) + ((((((r114_z / $(256)) % $(8)) * $(16)) + (((r114_z / $(2048)) % $(128)) - $(48))) % $(16)) * $(256)) + (r114_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r114_value = r114_value.to(tl.bfloat16)
    r114_value = tl.broadcast_to(r114_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2) + r114_z, r114_value)
  }

private theorem source :
    (code 262144).surfaceBody = (Kernels.candidate.surfaceBody.drop 591).take 5 := rfl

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
    (output : rows ≤ limits "candidate_vslice_backward_2")
    (read0 : 32768 ≤ limits "candidate_vbmm_11")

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


private theorem word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_11" 32768 (fun _ => bf plus16))
    : MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_2" rows (fun _ => bf plus16) := by
  intro i live
  have fillWord (p : Option ComputeDType) : (backend (withBf16Add rest)).literal p .real 0.0 = store32 zero32 :=
    (mapped_literals (primitive (withBf16Add rest)) p).2.2.2.2.2.2.2.2.2
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_2" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  split
  all_goals
    first
    | rw [fillWord]; exact congrArg bf strict_zero.2.2.2.2.2.2.1
    | rw [input0 _ (by first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega)]; rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_11" 32768 (fun _ => bf plus16))
    : ∃ t, Trace (backend (withBf16Add rest)) limits ((Kernels.candidate.surfaceBody.drop 591).take 5) s t ∧
        MemoryAs t "candidate_vslice_backward_2" 262144 (fun _ => bf plus16) := by
  let t := evaluate rest 262144 s
  have ran : Trace (backend (withBf16Add rest)) limits (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s (by decide +kernel)
    (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 262144 s input0⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.ScatterV1
