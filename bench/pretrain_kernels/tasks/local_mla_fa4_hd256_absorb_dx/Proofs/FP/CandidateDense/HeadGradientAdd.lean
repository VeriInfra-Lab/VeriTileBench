import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open Arithmetic (withBf16Add withBf16Negate bf16_add bf16_negate)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev machine (rest : Algebra Word) := backend (withBf16Add (withBf16Negate rest))

namespace Stage701

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_20_ptr : RegionName := "candidate_vbmm_20"
  let candidate_vbmm_21_ptr : RegionName := "candidate_vbmm_21"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  triton {
    r138_z = tl.arange($(rows))
    r138_value = (tl.load($(candidate_vbmm_20_ptr) + ((((r138_z / $(512)) % $(256)) * $(512)) + (r138_z % $(512))), dtype=tl.bfloat16) + tl.load($(candidate_vbmm_21_ptr) + ((((r138_z / $(512)) % $(256)) * $(512)) + (r138_z % $(512))), dtype=tl.bfloat16))
    r138_value = r138_value.to(tl.bfloat16)
    r138_value = tl.broadcast_to(r138_value, [$(rows)])
    tl.store($(candidate_vadd_14_ptr) + r138_z, r138_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "candidate_vbmm_20") (read1 : 131072 ≤ b "candidate_vbmm_21") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vadd_14") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 701).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 701).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vbmm_20" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vbmm_21" 131072 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_14" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_14" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  let addr := i / 512 % 256 * 512 + i % 512
  have bounded : addr < 131072 := by
    unfold addr
    omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((machine rest).binary none .bf16 .add
      ((s.mem "candidate_vbmm_20" addr).read .bf16)
      ((s.mem "candidate_vbmm_21" addr).read .bf16))) = _
  rw [mem0 addr bounded, mem1 addr bounded, read_bf]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    (FP.PermutePair.store16 (FP.add .ieeeValue plus16 plus16))) = _
  rw [show FP.add .ieeeValue plus16 plus16 = plus16 by decide +kernel]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vbmm_20" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vbmm_21" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 701).take 5) s t ∧
      MemoryAs t "candidate_vadd_14" 131072 (fun _ => bf plus16) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute_zero
end Stage701

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateDense
