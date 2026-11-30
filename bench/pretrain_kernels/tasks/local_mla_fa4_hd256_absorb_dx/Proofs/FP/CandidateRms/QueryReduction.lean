import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf one16 sixteen32 inverse16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 negative32 reduceSum)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open GradientModel (inverseCube thirtyTwo32 literal_half literal_negative_half literal_two
  literal_query_width literal_key_width negate narrow_zero)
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

private abbrev machine (rest : Algebra Word) := GradientModel.candidate rest

namespace Stage923

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_49_ptr : RegionName := "candidate_vmul_49"
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  triton {
    r181_z = tl.arange($(rows))
    r181_lane = tl.arange($(256))
    r181_value = tl.sum(tl.load($(candidate_vmul_49_ptr) + ((((r181_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r181_z[:, None] % $(128)) * $(256)) + r181_lane[None, :]), dtype=tl.float32), axis=1)
    r181_value = r181_value.to(tl.float32)
    r181_value = tl.broadcast_to(r181_value, [$(rows)])
    tl.store($(candidate_vsum_5_ptr) + r181_z, r181_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "candidate_vmul_49") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vsum_5") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 923).take 6 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vmul_49" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vsum_5" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_5" _ _ i live]
  let sourceWord (lane : Fin 256) :=
    (s.mem "candidate_vmul_49" (i / 128 % 2 * 32768 + i % 128 * 256 + lane.val)).read .real
  have read_word (lane : Fin 256) : sourceWord lane = store32 zero32 := by
    have bound := lane.isLt
    unfold sourceWord
    rw [mem0 _ (by omega), read_fp]
  change Cell.mk .real ((machine rest).cast (some .fp32) .real .real (store32
    ((List.finRange 256).foldl (fun acc lane => FP.add .ieeeValue acc (sourceWord lane).f32) zero32))) = _
  simp only [read_word, store32]
  have sum_zero (terms : List (Fin 256)) :
      terms.foldl (fun acc _ => FP.add .ieeeValue acc zero32) zero32 = zero32 := by
    induction terms with
    | nil => rfl
    | cons _ _ tail =>
      rw [List.foldl_cons, show FP.add .ieeeValue zero32 zero32 = zero32 by decide +kernel]
      exact tail
  rw [sum_zero]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_49" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 923).take 6) s t ∧
      MemoryAs t "candidate_vsum_5" 256 (fun _ => fp zero32) := by
  let t := evaluate rest 256 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage923

namespace Stage929

def code (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vpow_5_ptr : RegionName := "candidate_vpow_5"
  triton {
    r182_z = tl.arange($(rows))
    r182_value = ((tl.load($(candidate_vrsqrt_ptr) + ((((r182_z / $(128)) % $(2)) * $(128)) + (r182_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r182_z / $(128)) % $(2)) * $(128)) + (r182_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r182_z / $(128)) % $(2)) * $(128)) + (r182_z % $(128))), dtype=tl.float32)))
    r182_value = r182_value.to(tl.float32)
    r182_value = tl.broadcast_to(r182_value, [$(rows)])
    tl.store($(candidate_vpow_5_ptr) + r182_z, r182_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 256 ≤ b "candidate_vrsqrt") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vpow_5") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 929).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vpow_5" rows (fun _ => fp inverseCube) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_5" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, read_fp, literal_half, literal_negative_half, literal_two,
    literal_query_width, literal_key_width, negate, narrow_zero, GradientModel.fp32_load,
    GradientModel.fp32_cast, GradientModel.word_fp32, RotaryArithmetic.word_bf16,
    GradientModel.widen, GradientModel.multiply, GradientModel.divide, GradientModel.add,
    GradientModel.widen_zero, GradientModel.widen_one, GradientModel.widen_gain,
    GradientModel.mul_key_gain_zero, GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero,
    GradientModel.mul_inverse_zero, GradientModel.cube_inverse, GradientModel.mul_half_zero,
    GradientModel.mul_cube_zero, GradientModel.div_key_zero, GradientModel.div_query_zero,
    GradientModel.double_sixteen, GradientModel.mul_double_zero, GradientModel.add_zeros]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 929).take 5) s t ∧
      MemoryAs t "candidate_vpow_5" 256 (fun _ => fp inverseCube) := by
  let t := evaluate rest 256 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage929

namespace Stage934

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  let candidate_vmul_51_ptr : RegionName := "candidate_vmul_51"
  triton {
    r183_z = tl.arange($(rows))
    r183_value = (tl.load($(candidate_vsum_5_ptr) + ((((r183_z / $(128)) % $(2)) * $(128)) + (r183_z % $(128))), dtype=tl.float32) * -0.5)
    r183_value = r183_value.to(tl.float32)
    r183_value = tl.broadcast_to(r183_value, [$(rows)])
    tl.store($(candidate_vmul_51_ptr) + r183_z, r183_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 256 ≤ b "candidate_vsum_5") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vmul_51") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 934).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vsum_5" 256 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_51" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_51" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, read_fp, literal_half, literal_negative_half, literal_two,
    literal_query_width, literal_key_width, negate, narrow_zero, GradientModel.fp32_load,
    GradientModel.fp32_cast, GradientModel.word_fp32, RotaryArithmetic.word_bf16,
    GradientModel.widen, GradientModel.multiply, GradientModel.divide, GradientModel.add,
    GradientModel.widen_zero, GradientModel.widen_one, GradientModel.widen_gain,
    GradientModel.mul_key_gain_zero, GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero,
    GradientModel.mul_inverse_zero, GradientModel.cube_inverse, GradientModel.mul_half_zero,
    GradientModel.mul_cube_zero, GradientModel.div_key_zero, GradientModel.div_query_zero,
    GradientModel.double_sixteen, GradientModel.mul_double_zero, GradientModel.add_zeros]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_5" 256 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 934).take 5) s t ∧
      MemoryAs t "candidate_vmul_51" 256 (fun _ => fp negative32) := by
  let t := evaluate rest 256 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage934

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms
