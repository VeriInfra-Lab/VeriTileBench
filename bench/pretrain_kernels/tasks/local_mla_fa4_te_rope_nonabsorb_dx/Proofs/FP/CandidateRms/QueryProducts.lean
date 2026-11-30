import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRms

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (model MemoryAs sum_real sum_fp32 bf fp read_fp read_bf one16 sixteen32 inverse16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 negative32 reduceSum)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_hd256_absorb_dx.GradientModel (inverseCube thirtyTwo32)
open RotaryMachine (profile machine literal_negative_half literal_two)
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_absorb_varlen_dx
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
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices



namespace Stage769

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  let candidate_vto_copy_42_ptr : RegionName := "candidate_vto_copy_42"
  triton {
    r149_z = tl.arange($(rows))
    r149_value = tl.load($(candidate_vmm_6_ptr) + ((((r149_z / $(32768)) % $(2)) * $(32768)) + (((r149_z / $(256)) % $(128)) * $(256)) + (r149_z % $(256))), dtype=tl.bfloat16)
    r149_value = r149_value.to(tl.float32)
    r149_value = tl.broadcast_to(r149_value, [$(rows)])
    tl.store($(candidate_vto_copy_42_ptr) + r149_z, r149_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "candidate_vmm_6") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vto_copy_42") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 769).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmm_6" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vto_copy_42" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_42" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, read_fp, literal_negative_half, literal_two, RotaryMachine.literal_width, RotaryMachine.fp32_load, RotaryMachine.fp32_cast,
    RotaryMachine.widen, RotaryMachine.narrow, RotaryMachine.multiply, RotaryMachine.add, RotaryMachine.divide,
    GradientModel.word_fp32, RotaryArithmetic.word_bf16, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero,
    GradientModel.cube_inverse, GradientModel.mul_half_zero, GradientModel.mul_cube_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros, GradientZeroWords.narrowed]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmm_6" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 769).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_42" 65536 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage769

namespace Stage774

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_42_ptr : RegionName := "candidate_vto_copy_42"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  triton {
    r150_z = tl.arange($(rows))
    r150_value = (tl.load($(candidate_vto_copy_42_ptr) + ((((r150_z / $(32768)) % $(2)) * $(32768)) + (((r150_z / $(256)) % $(128)) * $(256)) + (r150_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_1_ptr) + (r150_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r150_value = r150_value.to(tl.float32)
    r150_value = tl.broadcast_to(r150_value, [$(rows)])
    tl.store($(candidate_vmul_38_ptr) + r150_z, r150_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "candidate_vto_copy_42") (read1 : 256 ≤ b "candidate_vto_copy_1") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_38") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 774).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vto_copy_42" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_38" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_38" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_negative_half, literal_two, RotaryMachine.literal_width, RotaryMachine.fp32_load, RotaryMachine.fp32_cast,
    RotaryMachine.widen, RotaryMachine.narrow, RotaryMachine.multiply, RotaryMachine.add, RotaryMachine.divide,
    GradientModel.word_fp32, RotaryArithmetic.word_bf16, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero,
    GradientModel.cube_inverse, GradientModel.mul_half_zero, GradientModel.mul_cube_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros, GradientZeroWords.narrowed]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vto_copy_42" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 774).take 5) s t ∧
      MemoryAs t "candidate_vmul_38" 65536 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage774

namespace Stage779

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vmul_39_ptr : RegionName := "candidate_vmul_39"
  triton {
    r151_z = tl.arange($(rows))
    r151_value = (tl.load($(candidate_vmul_38_ptr) + ((((r151_z / $(32768)) % $(2)) * $(32768)) + (((r151_z / $(256)) % $(128)) * $(256)) + (r151_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vto_copy_20_ptr) + ((((r151_z / $(32768)) % $(2)) * $(32768)) + (((r151_z / $(256)) % $(128)) * $(256)) + (r151_z % $(256))), dtype=tl.float32))
    r151_value = r151_value.to(tl.float32)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(candidate_vmul_39_ptr) + r151_z, r151_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "candidate_vmul_38") (read1 : 65536 ≤ b "candidate_vto_copy_20") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_39") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 779).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_38" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_39" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_39" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_negative_half, literal_two, RotaryMachine.literal_width, RotaryMachine.fp32_load, RotaryMachine.fp32_cast,
    RotaryMachine.widen, RotaryMachine.narrow, RotaryMachine.multiply, RotaryMachine.add, RotaryMachine.divide,
    GradientModel.word_fp32, RotaryArithmetic.word_bf16, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero,
    GradientModel.cube_inverse, GradientModel.mul_half_zero, GradientModel.mul_cube_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros, GradientZeroWords.narrowed]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_38" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 779).take 5) s t ∧
      MemoryAs t "candidate_vmul_39" 65536 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage779

namespace Stage784

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vmul_40_ptr : RegionName := "candidate_vmul_40"
  triton {
    r152_z = tl.arange($(rows))
    r152_value = (tl.load($(candidate_vmul_38_ptr) + ((((r152_z / $(32768)) % $(2)) * $(32768)) + (((r152_z / $(256)) % $(128)) * $(256)) + (r152_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r152_z / $(32768)) % $(2)) * $(128)) + ((r152_z / $(256)) % $(128))), dtype=tl.float32))
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(rows)])
    tl.store($(candidate_vmul_40_ptr) + r152_z, r152_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "candidate_vmul_38") (read1 : 256 ≤ b "candidate_vrsqrt") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_40") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, reduceSum, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 784).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_38" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_40" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_40" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, read_fp, literal_negative_half, literal_two, RotaryMachine.literal_width, RotaryMachine.fp32_load, RotaryMachine.fp32_cast,
    RotaryMachine.widen, RotaryMachine.narrow, RotaryMachine.multiply, RotaryMachine.add, RotaryMachine.divide,
    GradientModel.word_fp32, RotaryArithmetic.word_bf16, GradientModel.widen_zero, GradientModel.widen_one,
    GradientModel.mul_query_gain_zero, GradientModel.mul_sixteen_zero, GradientModel.mul_inverse_zero,
    GradientModel.cube_inverse, GradientModel.mul_half_zero, GradientModel.mul_cube_zero,
    GradientModel.div_query_zero, GradientModel.double_sixteen, GradientModel.mul_double_zero,
    GradientModel.add_zeros, GradientZeroWords.narrowed]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_38" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 784).take 5) s t ∧
      MemoryAs t "candidate_vmul_40" 65536 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage784

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRms
