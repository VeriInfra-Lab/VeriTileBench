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



namespace Stage697

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_32_ptr : RegionName := "candidate_vmul_32"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    r136_z = tl.arange($(rows))
    r136_lane = tl.arange($(256))
    r136_value = tl.sum(tl.load($(candidate_vmul_32_ptr) + ((((r136_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r136_z[:, None] % $(128)) * $(256)) + r136_lane[None, :]), dtype=tl.float32), axis=1)
    r136_value = r136_value.to(tl.float32)
    r136_value = tl.broadcast_to(r136_value, [$(rows)])
    tl.store($(candidate_vsum_2_ptr) + r136_z, r136_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_32") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vsum_2") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 697).take 6 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vmul_32" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vsum_2" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_2" _ _ i live]
  let sourceWord (lane : Fin 256) :=
    (s.mem "candidate_vmul_32" (i / 128 % 2 * 32768 + i % 128 * 256 + lane.val)).read .real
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_32" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 697).take 6) s t ∧
      MemoryAs t "candidate_vsum_2" 256 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage697

namespace Stage703

def code (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vpow_6_ptr : RegionName := "candidate_vpow_6"
  triton {
    r137_z = tl.arange($(rows))
    r137_value = ((tl.load($(candidate_vrsqrt_1_ptr) + ((((r137_z / $(128)) % $(2)) * $(128)) + (r137_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + ((((r137_z / $(128)) % $(2)) * $(128)) + (r137_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + ((((r137_z / $(128)) % $(2)) * $(128)) + (r137_z % $(128))), dtype=tl.float32)))
    r137_value = r137_value.to(tl.float32)
    r137_value = tl.broadcast_to(r137_value, [$(rows)])
    tl.store($(candidate_vpow_6_ptr) + r137_z, r137_value)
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
    (read0 : 256 ≤ b "candidate_vrsqrt_1") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vpow_6") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 703).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vpow_6" rows (fun _ => fp inverseCube) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_6" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 703).take 5) s t ∧
      MemoryAs t "candidate_vpow_6" 256 (fun _ => fp inverseCube) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage703

namespace Stage708

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vmul_34_ptr : RegionName := "candidate_vmul_34"
  triton {
    r138_z = tl.arange($(rows))
    r138_value = (tl.load($(candidate_vsum_2_ptr) + ((((r138_z / $(128)) % $(2)) * $(128)) + (r138_z % $(128))), dtype=tl.float32) * -0.5)
    r138_value = r138_value.to(tl.float32)
    r138_value = tl.broadcast_to(r138_value, [$(rows)])
    tl.store($(candidate_vmul_34_ptr) + r138_z, r138_value)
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
    (read0 : 256 ≤ b "candidate_vsum_2") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vmul_34") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 708).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vsum_2" 256 (fun _ => fp zero32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_34" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_34" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_2" 256 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 708).take 5) s t ∧
      MemoryAs t "candidate_vmul_34" 256 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage708

namespace Stage713

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_34_ptr : RegionName := "candidate_vmul_34"
  let candidate_vpow_6_ptr : RegionName := "candidate_vpow_6"
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  triton {
    r139_z = tl.arange($(rows))
    r139_value = (tl.load($(candidate_vmul_34_ptr) + ((((r139_z / $(128)) % $(2)) * $(128)) + (r139_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vpow_6_ptr) + ((((r139_z / $(128)) % $(2)) * $(128)) + (r139_z % $(128))), dtype=tl.float32))
    r139_value = r139_value.to(tl.float32)
    r139_value = tl.broadcast_to(r139_value, [$(rows)])
    tl.store($(candidate_vmul_35_ptr) + r139_z, r139_value)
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
    (read0 : 256 ≤ b "candidate_vmul_34") (read1 : 256 ≤ b "candidate_vpow_6") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vmul_35") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 713).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vmul_34" 256 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_6" 256 (fun _ => fp inverseCube)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_35" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_35" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_34" 256 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_6" 256 (fun _ => fp inverseCube)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 713).take 5) s t ∧
      MemoryAs t "candidate_vmul_35" 256 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage713

namespace Stage718

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  triton {
    r140_z = tl.arange($(rows))
    r140_value = (tl.load($(candidate_vmul_35_ptr) + ((((r140_z / $(32768)) % $(2)) * $(128)) + ((r140_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r140_value = r140_value.to(tl.float32)
    r140_value = tl.broadcast_to(r140_value, [$(rows)])
    tl.store($(candidate_vdiv_3_ptr) + r140_z, r140_value)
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
    (read0 : 256 ≤ b "candidate_vmul_35") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vdiv_3") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 718).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_35" 256 (fun _ => fp negative32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vdiv_3" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vdiv_3" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_35" 256 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 718).take 5) s t ∧
      MemoryAs t "candidate_vdiv_3" 65536 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage718

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRms
