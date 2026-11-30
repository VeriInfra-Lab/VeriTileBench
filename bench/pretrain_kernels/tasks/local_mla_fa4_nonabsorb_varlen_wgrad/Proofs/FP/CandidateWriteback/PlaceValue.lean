import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateWriteback.PlaceValue

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_bf read_fp canonical_fp32_load inverse16 mapped_literals strict_zero witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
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

private abbrev limits := BufferBounds.bounds

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_17 : RegionName := "candidate_vbmm_17"
  let candidate_vslice_backward_6 : RegionName := "candidate_vslice_backward_6"
  triton {
    r133_z = tl.arange($(rows))
    r133_value = tl.where(((((r133_z / $(256)) % $(256)) >= $(128)) & (((r133_z / $(256)) % $(256)) < $(256)) & ((((r133_z / $(256)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vbmm_17) + (((r133_z % $(256)) * $(1024)) + (((((((r133_z / $(65536)) % $(8)) * $(32768)) + ((((r133_z / $(256)) % $(256)) - $(128)) * $(256)) + (r133_z % $(256))) / $(32768)) % $(8)) * $(128)) + (((((r133_z / $(65536)) % $(8)) * $(128)) + (((r133_z / $(256)) % $(256)) - $(128))) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r133_value = r133_value.to(tl.bfloat16)
    r133_value = tl.broadcast_to(r133_value, [$(rows)])
    tl.store($(candidate_vslice_backward_6) + r133_z, r133_value)
  }

private theorem source :
    (code 524288).surfaceBody = (Kernels.candidate.surfaceBody.drop 686).take 5 := rfl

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
    (output : rows ≤ limits "candidate_vslice_backward_6")
    (read0 : 262144 ≤ limits "candidate_vbmm_17")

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
    (input0 : MemoryAs s "candidate_vbmm_17" 262144 (fun _ => bf plus16))
    : MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_6" rows (fun _ => bf plus16) := by
  intro i live
  have fillWord (p : Option ComputeDType) : (backend (withBf16Add rest)).literal p .real 0.0 = store32 zero32 :=
    (mapped_literals (primitive (withBf16Add rest)) p).2.2.2.2.2.2.2.2.2
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_6" _ _ i live]
  simp only [Fin.val_mk, canonical_fp32_load]
  split
  all_goals
    first
    | rw [fillWord]; exact congrArg bf strict_zero.2.2.2.2.2.2.1
    | rw [input0 _ (by first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega)]; rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_17" 262144 (fun _ => bf plus16))
    : ∃ t, Trace (backend (withBf16Add rest)) limits ((Kernels.candidate.surfaceBody.drop 686).take 5) s t ∧
        MemoryAs t "candidate_vslice_backward_6" 524288 (fun _ => bf plus16) := by
  let t := evaluate rest 524288 s
  have ran : Trace (backend (withBf16Add rest)) limits (code 524288).surfaceBody s t.val :=
    ⟨t.property, safe rest 524288 s (by decide +kernel)
    (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, word rest 524288 s input0⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateWriteback.PlaceValue
