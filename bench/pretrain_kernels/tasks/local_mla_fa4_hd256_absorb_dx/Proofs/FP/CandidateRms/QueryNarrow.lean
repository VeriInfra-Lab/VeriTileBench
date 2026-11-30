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

namespace Stage959

def code (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  let candidate_vmul_53_ptr : RegionName := "candidate_vmul_53"
  let candidate_vmul_54_ptr : RegionName := "candidate_vmul_54"
  triton {
    r188_z = tl.arange($(rows))
    r188_value = (tl.load($(candidate_vdiv_1_ptr) + ((((r188_z / $(32768)) % $(2)) * $(32768)) + (((r188_z / $(256)) % $(128)) * $(256)) + (r188_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vmul_53_ptr) + ((((r188_z / $(32768)) % $(2)) * $(32768)) + (((r188_z / $(256)) % $(128)) * $(256)) + (r188_z % $(256))), dtype=tl.float32))
    r188_value = r188_value.to(tl.float32)
    r188_value = tl.broadcast_to(r188_value, [$(rows)])
    tl.store($(candidate_vmul_54_ptr) + r188_z, r188_value)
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
    (read0 : 65536 ≤ b "candidate_vdiv_1") (read1 : 65536 ≤ b "candidate_vmul_53") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_54") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 959).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vdiv_1" 65536 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_53" 65536 (fun _ => fp thirtyTwo32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_54" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_54" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_half, literal_negative_half, literal_two,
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vdiv_1" 65536 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_53" 65536 (fun _ => fp thirtyTwo32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 959).take 5) s t ∧
      MemoryAs t "candidate_vmul_54" 65536 (fun _ => fp negative32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage959

namespace Stage964

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_50_ptr : RegionName := "candidate_vmul_50"
  let candidate_vmul_54_ptr : RegionName := "candidate_vmul_54"
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  triton {
    r189_z = tl.arange($(rows))
    r189_value = (tl.load($(candidate_vmul_50_ptr) + ((((r189_z / $(32768)) % $(2)) * $(32768)) + (((r189_z / $(256)) % $(128)) * $(256)) + (r189_z % $(256))), dtype=tl.float32) + tl.load($(candidate_vmul_54_ptr) + ((((r189_z / $(32768)) % $(2)) * $(32768)) + (((r189_z / $(256)) % $(128)) * $(256)) + (r189_z % $(256))), dtype=tl.float32))
    r189_value = r189_value.to(tl.float32)
    r189_value = tl.broadcast_to(r189_value, [$(rows)])
    tl.store($(candidate_vadd_22_ptr) + r189_z, r189_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_50") (read1 : 65536 ≤ b "candidate_vmul_54") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vadd_22") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 964).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_54" 65536 (fun _ => fp negative32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_22" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_22" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_half, literal_negative_half, literal_two,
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_54" 65536 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 964).take 5) s t ∧
      MemoryAs t "candidate_vadd_22" 65536 (fun _ => fp zero32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage964

namespace Stage969

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  let candidate_vto_copy_55_ptr : RegionName := "candidate_vto_copy_55"
  triton {
    r190_z = tl.arange($(rows))
    r190_value = tl.load($(candidate_vadd_22_ptr) + ((((r190_z / $(32768)) % $(2)) * $(32768)) + (((r190_z / $(256)) % $(128)) * $(256)) + (r190_z % $(256))), dtype=tl.float32)
    r190_value = r190_value.to(tl.bfloat16)
    r190_value = tl.broadcast_to(r190_value, [$(rows)])
    tl.store($(candidate_vto_copy_55_ptr) + r190_z, r190_value)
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
    (read0 : 65536 ≤ b "candidate_vadd_22") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vto_copy_55") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 969).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vadd_22" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_55" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_55" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_22" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 969).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_55" 65536 (fun _ => bf plus16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage969

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms
