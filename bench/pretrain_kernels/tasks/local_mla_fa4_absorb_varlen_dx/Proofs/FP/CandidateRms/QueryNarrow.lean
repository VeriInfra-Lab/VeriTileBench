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


namespace Stage1213

def code (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  let candidate_vmul_62_ptr : RegionName := "candidate_vmul_62"
  let candidate_vmul_63_ptr : RegionName := "candidate_vmul_63"
  triton {
    r239_z = tl.arange($(rows))
    r239_value = (tl.load($(candidate_vdiv_2_ptr) + ((((r239_z / $(256)) % $(128)) * $(256)) + (r239_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vmul_62_ptr) + ((((r239_z / $(256)) % $(128)) * $(256)) + (r239_z % $(256))), dtype=tl.float32))
    r239_value = r239_value.to(tl.float32)
    r239_value = tl.broadcast_to(r239_value, [$(rows)])
    tl.store($(candidate_vmul_63_ptr) + r239_z, r239_value)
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
    (read0 : 32768 ≤ b "candidate_vdiv_2") (read1 : 32768 ≤ b "candidate_vmul_62") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vmul_63") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1213).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vdiv_2" 32768 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_62" 32768 (fun _ => fp thirtyTwo32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_63" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_63" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_negative_half, literal_two,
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vdiv_2" 32768 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_62" 32768 (fun _ => fp thirtyTwo32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1213).take 5) s t ∧
      MemoryAs t "candidate_vmul_63" 32768 (fun _ => fp negative32) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1213

namespace Stage1218

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_59_ptr : RegionName := "candidate_vmul_59"
  let candidate_vmul_63_ptr : RegionName := "candidate_vmul_63"
  let candidate_vadd_26_ptr : RegionName := "candidate_vadd_26"
  triton {
    r240_z = tl.arange($(rows))
    r240_value = (tl.load($(candidate_vmul_59_ptr) + ((((r240_z / $(256)) % $(128)) * $(256)) + (r240_z % $(256))), dtype=tl.float32) + tl.load($(candidate_vmul_63_ptr) + ((((r240_z / $(256)) % $(128)) * $(256)) + (r240_z % $(256))), dtype=tl.float32))
    r240_value = r240_value.to(tl.float32)
    r240_value = tl.broadcast_to(r240_value, [$(rows)])
    tl.store($(candidate_vadd_26_ptr) + r240_z, r240_value)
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
    (read0 : 32768 ≤ b "candidate_vmul_59") (read1 : 32768 ≤ b "candidate_vmul_63") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vadd_26") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1218).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vmul_59" 32768 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_63" 32768 (fun _ => fp negative32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_26" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_26" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_negative_half, literal_two,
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_59" 32768 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_63" 32768 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1218).take 5) s t ∧
      MemoryAs t "candidate_vadd_26" 32768 (fun _ => fp zero32) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1218

namespace Stage1223

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_26_ptr : RegionName := "candidate_vadd_26"
  let candidate_vto_copy_73_ptr : RegionName := "candidate_vto_copy_73"
  triton {
    r241_z = tl.arange($(rows))
    r241_value = tl.load($(candidate_vadd_26_ptr) + ((((r241_z / $(256)) % $(128)) * $(256)) + (r241_z % $(256))), dtype=tl.float32)
    r241_value = r241_value.to(tl.bfloat16)
    r241_value = tl.broadcast_to(r241_value, [$(rows)])
    tl.store($(candidate_vto_copy_73_ptr) + r241_z, r241_value)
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
    (read0 : 32768 ≤ b "candidate_vadd_26") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vto_copy_73") :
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
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1223).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vadd_26" 32768 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_73" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_73" _ _ i live]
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
  change Cell.mk .bf16 ((machine rest).cast none .real .bf16 (store32 zero32)) = bf plus16
  rw [AdjointModel.narrow]
  exact congrArg bf (by decide +kernel)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_26" 32768 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1223).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_73" 32768 (fun _ => bf plus16) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1223

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateRms
