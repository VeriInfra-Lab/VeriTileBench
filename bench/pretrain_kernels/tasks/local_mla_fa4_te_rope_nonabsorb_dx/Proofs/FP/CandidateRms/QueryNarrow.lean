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



namespace Stage815

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vpow_9_ptr : RegionName := "candidate_vpow_9"
  triton {
    r158_z = tl.arange($(rows))
    r158_value = ((tl.load($(candidate_vto_copy_20_ptr) + ((((r158_z / $(32768)) % $(2)) * $(32768)) + (((r158_z / $(256)) % $(128)) * $(256)) + (r158_z % $(256))), dtype=tl.float32)))
    r158_value = r158_value.to(tl.float32)
    r158_value = tl.broadcast_to(r158_value, [$(rows)])
    tl.store($(candidate_vpow_9_ptr) + r158_z, r158_value)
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
    (read0 : 65536 ≤ b "candidate_vto_copy_20") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vpow_9") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 815).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vpow_9" rows (fun _ => fp sixteen32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_9" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 815).take 5) s t ∧
      MemoryAs t "candidate_vpow_9" 65536 (fun _ => fp sixteen32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage815

namespace Stage820

def code (rows : Nat) : ComputeKernel :=
  let candidate_vpow_9_ptr : RegionName := "candidate_vpow_9"
  let candidate_vmul_43_ptr : RegionName := "candidate_vmul_43"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = (tl.load($(candidate_vpow_9_ptr) + ((((r159_z / $(32768)) % $(2)) * $(32768)) + (((r159_z / $(256)) % $(128)) * $(256)) + (r159_z % $(256))), dtype=tl.float32) * 2.0)
    r159_value = r159_value.to(tl.float32)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(candidate_vmul_43_ptr) + r159_z, r159_value)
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
    (read0 : 65536 ≤ b "candidate_vpow_9") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_43") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 820).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vpow_9" 65536 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_43" rows (fun _ => fp thirtyTwo32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_43" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vpow_9" 65536 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 820).take 5) s t ∧
      MemoryAs t "candidate_vmul_43" 65536 (fun _ => fp thirtyTwo32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage820

namespace Stage825

def code (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_4_ptr : RegionName := "candidate_vdiv_4"
  let candidate_vmul_43_ptr : RegionName := "candidate_vmul_43"
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  triton {
    r160_z = tl.arange($(rows))
    r160_value = (tl.load($(candidate_vdiv_4_ptr) + ((((r160_z / $(32768)) % $(2)) * $(32768)) + (((r160_z / $(256)) % $(128)) * $(256)) + (r160_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vmul_43_ptr) + ((((r160_z / $(32768)) % $(2)) * $(32768)) + (((r160_z / $(256)) % $(128)) * $(256)) + (r160_z % $(256))), dtype=tl.float32))
    r160_value = r160_value.to(tl.float32)
    r160_value = tl.broadcast_to(r160_value, [$(rows)])
    tl.store($(candidate_vmul_44_ptr) + r160_z, r160_value)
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
    (read0 : 65536 ≤ b "candidate_vdiv_4") (read1 : 65536 ≤ b "candidate_vmul_43") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_44") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 825).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vdiv_4" 65536 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_43" 65536 (fun _ => fp thirtyTwo32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_44" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_44" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vdiv_4" 65536 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vmul_43" 65536 (fun _ => fp thirtyTwo32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 825).take 5) s t ∧
      MemoryAs t "candidate_vmul_44" 65536 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage825

namespace Stage830

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_40_ptr : RegionName := "candidate_vmul_40"
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  triton {
    r161_z = tl.arange($(rows))
    r161_value = (tl.load($(candidate_vmul_40_ptr) + ((((r161_z / $(32768)) % $(2)) * $(32768)) + (((r161_z / $(256)) % $(128)) * $(256)) + (r161_z % $(256))), dtype=tl.float32) + tl.load($(candidate_vmul_44_ptr) + ((((r161_z / $(32768)) % $(2)) * $(32768)) + (((r161_z / $(256)) % $(128)) * $(256)) + (r161_z % $(256))), dtype=tl.float32))
    r161_value = r161_value.to(tl.float32)
    r161_value = tl.broadcast_to(r161_value, [$(rows)])
    tl.store($(candidate_vadd_17_ptr) + r161_z, r161_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_40") (read1 : 65536 ≤ b "candidate_vmul_44") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vadd_17") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 830).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_40" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_44" 65536 (fun _ => fp negative32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vadd_17" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_17" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_40" 65536 (fun _ => fp zero32)) (mem1 : MemoryAs s "candidate_vmul_44" 65536 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 830).take 5) s t ∧
      MemoryAs t "candidate_vadd_17" 65536 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage830

namespace Stage835

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  let candidate_vto_copy_43_ptr : RegionName := "candidate_vto_copy_43"
  triton {
    r162_z = tl.arange($(rows))
    r162_value = tl.load($(candidate_vadd_17_ptr) + ((((r162_z / $(32768)) % $(2)) * $(32768)) + (((r162_z / $(256)) % $(128)) * $(256)) + (r162_z % $(256))), dtype=tl.float32)
    r162_value = r162_value.to(tl.bfloat16)
    r162_value = tl.broadcast_to(r162_value, [$(rows)])
    tl.store($(candidate_vto_copy_43_ptr) + r162_z, r162_value)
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
    (read0 : 65536 ≤ b "candidate_vadd_17") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vto_copy_43") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 835).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vadd_17" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vto_copy_43" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_43" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_17" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 835).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_43" 65536 (fun _ => bf plus16) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage835

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRms
