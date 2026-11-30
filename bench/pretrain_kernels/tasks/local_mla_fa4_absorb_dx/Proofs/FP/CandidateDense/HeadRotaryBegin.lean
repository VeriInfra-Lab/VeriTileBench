import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16 store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate bf16_add bf16_negate)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev machine (rest : Algebra Word) := backend (withBf16Add (withBf16Negate rest))

namespace Stage687

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_8_ptr : RegionName := "candidate_vcat_8"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r135_z = tl.arange($(rows))
    r135_lane = tl.arange($(8))
    r135_value = tl.sum(tl.load($(candidate_vcat_8_ptr) + ((((r135_z[:, None] / $(64)) % $(256)) * $(1536)) + (r135_lane[None, :] * $(192)) + (r135_z[:, None] % $(64)) + $(128)), dtype=tl.bfloat16), axis=1)
    r135_value = r135_value.to(tl.bfloat16)
    r135_value = tl.broadcast_to(r135_value, [$(rows)])
    tl.store($(candidate_vsum_3_ptr) + r135_z, r135_value)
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
    (read0 : 393216 ≤ b "candidate_vcat_8") (rowsFit : rows ≤ 16384) (write : rows ≤ b "candidate_vsum_3") :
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

private theorem source :
    (code 16384).surfaceBody = (Kernels.candidate.surfaceBody.drop 687).take 6 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 687).take 6) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem zero_sum (lanes : List (Fin 8)) :
    lanes.foldl (fun acc _ => FP.add .ieeeValue acc plus16) plus16 = plus16 := by
  induction lanes with
  | nil => rfl
  | cons _ _ tail =>
    rw [List.foldl_cons, show FP.add .ieeeValue plus16 plus16 = plus16 by decide +kernel]
    exact tail

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (before : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vsum_3" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_3" _ _ i live]
  let sourceWord (lane : Fin 8) :=
    (s.mem "candidate_vcat_8" (i / 64 % 256 * 1536 + lane.val * 192 + i % 64 + 128)).read .bf16
  have read_word (lane : Fin 8) : sourceWord lane = store16 plus16 := by
    have bound := lane.isLt
    unfold sourceWord
    rw [before _ (by omega), read_bf]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16 (store16
    ((List.finRange 8).foldl (fun acc lane => FP.add .ieeeValue acc (sourceWord lane).bf) plus16))) = _
  simp only [read_word, store16]
  rw [zero_sum]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)
    (before : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 687).take 6) s t ∧
      MemoryAs t "candidate_vsum_3" 16384 (fun _ => bf plus16) := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest 16384 s before⟩

#axiomsClean execute_zero
end Stage687

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense
