import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateRms

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf one16 sixteen32 inverse16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 negative32 reduceSum)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_hd256_absorb_dx.GradientModel (inverseCube thirtyTwo32)
open local_mla_fa4_hd256_absorb_dx
open AdjointModel (machine literal_negative_half literal_two literal_query_width literal_key_width)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices


namespace Stage1085

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_51_ptr : RegionName := "candidate_vmul_51"
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  triton {
    r215_z = tl.arange($(rows))
    r215_lane = tl.arange($(512))
    r215_value = tl.sum(tl.load($(candidate_vmul_51_ptr) + ((r215_z[:, None] * $(512)) + r215_lane[None, :]), dtype=tl.float32), axis=1)
    r215_value = r215_value.to(tl.float32)
    r215_value = tl.broadcast_to(r215_value, [$(rows)])
    tl.store($(candidate_vsum_5_ptr) + r215_z, r215_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_51") (rowsFit : rows ≤ 128) (write : rows ≤ b "candidate_vsum_5") :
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
    (code 128).surfaceBody = (Kernels.candidate.surfaceBody.drop 1085).take 6 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) (mem0 : MemoryAs s "candidate_vmul_51" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vsum_5" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_5" _ _ i live]
  let sourceWord (lane : Fin 512) :=
    (s.mem "candidate_vmul_51" (i * 512 + lane.val)).read .real
  have read_word (lane : Fin 512) : sourceWord lane = store32 zero32 := by
    have bound := lane.isLt
    unfold sourceWord
    rw [mem0 (i * 512 + lane.val) (by omega), read_fp]
  change Cell.mk .real ((machine rest).cast (some .fp32) .real .real (store32
    ((List.finRange 512).foldl (fun acc lane => FP.add .ieeeValue acc (sourceWord lane).f32) zero32))) = _
  simp only [read_word, store32]
  have sum_zero (terms : List (Fin 512)) :
      terms.foldl (fun acc _ => FP.add .ieeeValue acc zero32) zero32 = zero32 := by
    induction terms with
    | nil => rfl
    | cons _ _ tail =>
      rw [List.foldl_cons, show FP.add .ieeeValue zero32 zero32 = zero32 by decide +kernel]
      exact tail
  rw [sum_zero]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_51" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1085).take 6) s t ∧
      MemoryAs t "candidate_vsum_5" 128 (fun _ => fp zero32) := by
  let t := evaluate rest 128 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 128).surfaceBody s t.val :=
    ⟨t.property, safe rest 128 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 128 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1085

namespace Stage1091

def code (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vpow_4_ptr : RegionName := "candidate_vpow_4"
  triton {
    r216_z = tl.arange($(rows))
    r216_value = ((tl.load($(candidate_vrsqrt_1_ptr) + r216_z, dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + r216_z, dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + r216_z, dtype=tl.float32)))
    r216_value = r216_value.to(tl.float32)
    r216_value = tl.broadcast_to(r216_value, [$(rows)])
    tl.store($(candidate_vpow_4_ptr) + r216_z, r216_value)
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
    (read0 : 128 ≤ b "candidate_vrsqrt_1") (rowsFit : rows ≤ 128) (write : rows ≤ b "candidate_vpow_4") :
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
    (code 128).surfaceBody = (Kernels.candidate.surfaceBody.drop 1091).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) (mem0 : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vpow_4" rows (fun _ => fp inverseCube) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_4" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, read_fp, literal_negative_half, literal_two,
    literal_key_width, literal_query_width, AdjointModel.widen, AdjointModel.narrow,
    AdjointModel.fp32_mul, AdjointModel.fp32_div, AdjointModel.fp32_add,
    GradientModel.word_fp32, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.widen_gain, GradientModel.mul_key_gain_zero, GradientModel.mul_query_gain_zero,
    GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero, GradientModel.cube_inverse,
    GradientModel.mul_half_zero, GradientModel.mul_cube_zero, GradientModel.div_key_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1091).take 5) s t ∧
      MemoryAs t "candidate_vpow_4" 128 (fun _ => fp inverseCube) := by
  let t := evaluate rest 128 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 128).surfaceBody s t.val :=
    ⟨t.property, safe rest 128 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 128 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1091

namespace Stage1096

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  let candidate_vmul_53_ptr : RegionName := "candidate_vmul_53"
  triton {
    r217_z = tl.arange($(rows))
    r217_value = (tl.load($(candidate_vsum_5_ptr) + r217_z, dtype=tl.float32) * -0.5)
    r217_value = r217_value.to(tl.float32)
    r217_value = tl.broadcast_to(r217_value, [$(rows)])
    tl.store($(candidate_vmul_53_ptr) + r217_z, r217_value)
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
    (read0 : 128 ≤ b "candidate_vsum_5") (rowsFit : rows ≤ 128) (write : rows ≤ b "candidate_vmul_53") :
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
    (code 128).surfaceBody = (Kernels.candidate.surfaceBody.drop 1096).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) (mem0 : MemoryAs s "candidate_vsum_5" 128 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_53" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_53" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, read_fp, literal_negative_half, literal_two,
    literal_key_width, literal_query_width, AdjointModel.widen, AdjointModel.narrow,
    AdjointModel.fp32_mul, AdjointModel.fp32_div, AdjointModel.fp32_add,
    GradientModel.word_fp32, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.widen_gain, GradientModel.mul_key_gain_zero, GradientModel.mul_query_gain_zero,
    GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero, GradientModel.cube_inverse,
    GradientModel.mul_half_zero, GradientModel.mul_cube_zero, GradientModel.div_key_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_5" 128 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1096).take 5) s t ∧
      MemoryAs t "candidate_vmul_53" 128 (fun _ => fp negative32) := by
  let t := evaluate rest 128 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 128).surfaceBody s t.val :=
    ⟨t.property, safe rest 128 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 128 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1096

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateRms
