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

namespace Stage811

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  let candidate_vto_copy_52_ptr : RegionName := "candidate_vto_copy_52"
  triton {
    r160_z = tl.arange($(rows))
    r160_value = tl.load($(candidate_vadd_14_ptr) + ((((r160_z / $(65536)) % $(2)) * $(65536)) + (((r160_z / $(512)) % $(128)) * $(512)) + (r160_z % $(512))), dtype=tl.bfloat16)
    r160_value = r160_value.to(tl.float32)
    r160_value = tl.broadcast_to(r160_value, [$(rows)])
    tl.store($(candidate_vto_copy_52_ptr) + r160_z, r160_value)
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
    (read0 : 131072 ≤ b "candidate_vadd_14") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vto_copy_52") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 811).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_52" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_52" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 811).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_52" 131072 (fun _ => fp zero32) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage811

namespace Stage816

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_52_ptr : RegionName := "candidate_vto_copy_52"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  triton {
    r161_z = tl.arange($(rows))
    r161_value = (tl.load($(candidate_vto_copy_52_ptr) + ((((r161_z / $(65536)) % $(2)) * $(65536)) + (((r161_z / $(512)) % $(128)) * $(512)) + (r161_z % $(512))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_4_ptr) + (r161_z % $(512)), dtype=tl.bfloat16), tl.float32))
    r161_value = r161_value.to(tl.float32)
    r161_value = tl.broadcast_to(r161_value, [$(rows)])
    tl.store($(candidate_vmul_41_ptr) + r161_z, r161_value)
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
    (read0 : 131072 ≤ b "candidate_vto_copy_52") (read1 : 512 ≤ b "candidate_vto_copy_4") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_41") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 816).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vto_copy_52" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_41" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_41" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vto_copy_52" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 816).take 5) s t ∧
      MemoryAs t "candidate_vmul_41" 131072 (fun _ => fp zero32) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage816

namespace Stage821

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmul_42_ptr : RegionName := "candidate_vmul_42"
  triton {
    r162_z = tl.arange($(rows))
    r162_value = (tl.load($(candidate_vmul_41_ptr) + ((((r162_z / $(65536)) % $(2)) * $(65536)) + (((r162_z / $(512)) % $(128)) * $(512)) + (r162_z % $(512))), dtype=tl.float32) * tl.load($(candidate_vto_copy_18_ptr) + ((((r162_z / $(65536)) % $(2)) * $(65536)) + (((r162_z / $(512)) % $(128)) * $(512)) + (r162_z % $(512))), dtype=tl.float32))
    r162_value = r162_value.to(tl.float32)
    r162_value = tl.broadcast_to(r162_value, [$(rows)])
    tl.store($(candidate_vmul_42_ptr) + r162_z, r162_value)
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
    (read0 : 131072 ≤ b "candidate_vmul_41") (read1 : 131072 ≤ b "candidate_vto_copy_18") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_42") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 821).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vmul_41" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_42" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_42" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_41" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 821).take 5) s t ∧
      MemoryAs t "candidate_vmul_42" 131072 (fun _ => fp zero32) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage821

namespace Stage826

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vmul_43_ptr : RegionName := "candidate_vmul_43"
  triton {
    r163_z = tl.arange($(rows))
    r163_value = (tl.load($(candidate_vmul_41_ptr) + ((((r163_z / $(65536)) % $(2)) * $(65536)) + (((r163_z / $(512)) % $(128)) * $(512)) + (r163_z % $(512))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_1_ptr) + ((((r163_z / $(65536)) % $(2)) * $(128)) + ((r163_z / $(512)) % $(128))), dtype=tl.float32))
    r163_value = r163_value.to(tl.float32)
    r163_value = tl.broadcast_to(r163_value, [$(rows)])
    tl.store($(candidate_vmul_43_ptr) + r163_z, r163_value)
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
    (read0 : 131072 ≤ b "candidate_vmul_41") (read1 : 256 ≤ b "candidate_vrsqrt_1") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_43") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 826).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vmul_41" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_43" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_43" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_41" 131072 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 826).take 5) s t ∧
      MemoryAs t "candidate_vmul_43" 131072 (fun _ => fp zero32) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage826

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRms
