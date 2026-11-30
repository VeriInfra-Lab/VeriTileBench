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


namespace Stage1065

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  let candidate_vto_copy_70_ptr : RegionName := "candidate_vto_copy_70"
  triton {
    r211_z = tl.arange($(rows))
    r211_value = tl.load($(candidate_vadd_18_ptr) + ((((r211_z / $(512)) % $(128)) * $(512)) + (r211_z % $(512))), dtype=tl.bfloat16)
    r211_value = r211_value.to(tl.float32)
    r211_value = tl.broadcast_to(r211_value, [$(rows)])
    tl.store($(candidate_vto_copy_70_ptr) + r211_z, r211_value)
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
    (read0 : 65536 ≤ b "candidate_vadd_18") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vto_copy_70") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 1065).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_70" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_70" _ _ i live]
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
  change fp (FP.cast .fp32 .ieeeValue plus16) = fp zero32
  exact congrArg fp (by decide +kernel)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1065).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_70" 65536 (fun _ => fp zero32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1065

namespace Stage1070

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_70_ptr : RegionName := "candidate_vto_copy_70"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vmul_50_ptr : RegionName := "candidate_vmul_50"
  triton {
    r212_z = tl.arange($(rows))
    r212_value = (tl.load($(candidate_vto_copy_70_ptr) + ((((r212_z / $(512)) % $(128)) * $(512)) + (r212_z % $(512))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_4_ptr) + (r212_z % $(512)), dtype=tl.bfloat16), tl.float32))
    r212_value = r212_value.to(tl.float32)
    r212_value = tl.broadcast_to(r212_value, [$(rows)])
    tl.store($(candidate_vmul_50_ptr) + r212_z, r212_value)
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
    (read0 : 65536 ≤ b "candidate_vto_copy_70") (read1 : 512 ≤ b "candidate_vto_copy_4") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_50") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 1070).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vto_copy_70" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_50" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_50" _ _ i live]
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
  change fp (FP.mul .ieeeValue zero32 (FP.cast .fp32 .ieeeValue keyLatent)) = fp zero32
  exact congrArg fp (by decide +kernel)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vto_copy_70" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1070).take 5) s t ∧
      MemoryAs t "candidate_vmul_50" 65536 (fun _ => fp zero32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1070

namespace Stage1075

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_50_ptr : RegionName := "candidate_vmul_50"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vmul_51_ptr : RegionName := "candidate_vmul_51"
  triton {
    r213_z = tl.arange($(rows))
    r213_value = (tl.load($(candidate_vmul_50_ptr) + ((((r213_z / $(512)) % $(128)) * $(512)) + (r213_z % $(512))), dtype=tl.float32) * tl.load($(candidate_vto_copy_20_ptr) + ((((r213_z / $(512)) % $(128)) * $(512)) + (r213_z % $(512))), dtype=tl.float32))
    r213_value = r213_value.to(tl.float32)
    r213_value = tl.broadcast_to(r213_value, [$(rows)])
    tl.store($(candidate_vmul_51_ptr) + r213_z, r213_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_50") (read1 : 65536 ≤ b "candidate_vto_copy_20") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_51") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 1075).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_51" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_51" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1075).take 5) s t ∧
      MemoryAs t "candidate_vmul_51" 65536 (fun _ => fp zero32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1075

namespace Stage1080

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_50_ptr : RegionName := "candidate_vmul_50"
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vmul_52_ptr : RegionName := "candidate_vmul_52"
  triton {
    r214_z = tl.arange($(rows))
    r214_value = (tl.load($(candidate_vmul_50_ptr) + ((((r214_z / $(512)) % $(128)) * $(512)) + (r214_z % $(512))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_1_ptr) + ((r214_z / $(512)) % $(128)), dtype=tl.float32))
    r214_value = r214_value.to(tl.float32)
    r214_value = tl.broadcast_to(r214_value, [$(rows)])
    tl.store($(candidate_vmul_52_ptr) + r214_z, r214_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_50") (read1 : 128 ≤ b "candidate_vrsqrt_1") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_52") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 1080).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_52" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_52" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_50" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1080).take 5) s t ∧
      MemoryAs t "candidate_vmul_52" 65536 (fun _ => fp zero32) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1080

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateRms
