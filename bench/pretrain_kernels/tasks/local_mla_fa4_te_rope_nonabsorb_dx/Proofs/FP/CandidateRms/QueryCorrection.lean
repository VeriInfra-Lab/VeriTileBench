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



namespace Stage789

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_39_ptr : RegionName := "candidate_vmul_39"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r153_z = tl.arange($(rows))
    r153_lane = tl.arange($(256))
    r153_value = tl.sum(tl.load($(candidate_vmul_39_ptr) + ((((r153_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r153_z[:, None] % $(128)) * $(256)) + r153_lane[None, :]), dtype=tl.float32), axis=1)
    r153_value = r153_value.to(tl.float32)
    r153_value = tl.broadcast_to(r153_value, [$(rows)])
    tl.store($(candidate_vsum_3_ptr) + r153_z, r153_value)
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
    (read0 : 65536 ≤ b "candidate_vmul_39") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vsum_3") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 789).take 6 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vmul_39" 65536 (fun _ => fp zero32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vsum_3" rows (fun _ => fp zero32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vsum_3" _ _ i live]
  let sourceWord (lane : Fin 256) :=
    (s.mem "candidate_vmul_39" (i / 128 % 2 * 32768 + i % 128 * 256 + lane.val)).read .real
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_39" 65536 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 789).take 6) s t ∧
      MemoryAs t "candidate_vsum_3" 256 (fun _ => fp zero32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage789

namespace Stage795

def code (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vpow_8_ptr : RegionName := "candidate_vpow_8"
  triton {
    r154_z = tl.arange($(rows))
    r154_value = ((tl.load($(candidate_vrsqrt_ptr) + ((((r154_z / $(128)) % $(2)) * $(128)) + (r154_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r154_z / $(128)) % $(2)) * $(128)) + (r154_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r154_z / $(128)) % $(2)) * $(128)) + (r154_z % $(128))), dtype=tl.float32)))
    r154_value = r154_value.to(tl.float32)
    r154_value = tl.broadcast_to(r154_value, [$(rows)])
    tl.store($(candidate_vpow_8_ptr) + r154_z, r154_value)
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
    (read0 : 256 ≤ b "candidate_vrsqrt") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vpow_8") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 795).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vpow_8" rows (fun _ => fp inverseCube) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_8" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 795).take 5) s t ∧
      MemoryAs t "candidate_vpow_8" 256 (fun _ => fp inverseCube) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage795

namespace Stage800

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  triton {
    r155_z = tl.arange($(rows))
    r155_value = (tl.load($(candidate_vsum_3_ptr) + ((((r155_z / $(128)) % $(2)) * $(128)) + (r155_z % $(128))), dtype=tl.float32) * -0.5)
    r155_value = r155_value.to(tl.float32)
    r155_value = tl.broadcast_to(r155_value, [$(rows)])
    tl.store($(candidate_vmul_41_ptr) + r155_z, r155_value)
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
    (read0 : 256 ≤ b "candidate_vsum_3") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vmul_41") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 800).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vsum_3" 256 (fun _ => fp zero32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_41" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_41" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 256 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 800).take 5) s t ∧
      MemoryAs t "candidate_vmul_41" 256 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage800

namespace Stage805

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  let candidate_vpow_8_ptr : RegionName := "candidate_vpow_8"
  let candidate_vmul_42_ptr : RegionName := "candidate_vmul_42"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = (tl.load($(candidate_vmul_41_ptr) + ((((r156_z / $(128)) % $(2)) * $(128)) + (r156_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vpow_8_ptr) + ((((r156_z / $(128)) % $(2)) * $(128)) + (r156_z % $(128))), dtype=tl.float32))
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(candidate_vmul_42_ptr) + r156_z, r156_value)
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
    (read0 : 256 ≤ b "candidate_vmul_41") (read1 : 256 ≤ b "candidate_vpow_8") (rowsFit : rows ≤ 256) (write : rows ≤ b "candidate_vmul_42") :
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
    (code 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 805).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 256) (mem0 : MemoryAs s "candidate_vmul_41" 256 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_8" 256 (fun _ => fp inverseCube)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vmul_42" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_42" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_41" 256 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_8" 256 (fun _ => fp inverseCube)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 805).take 5) s t ∧
      MemoryAs t "candidate_vmul_42" 256 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 256 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 256 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 256 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage805

namespace Stage810

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_42_ptr : RegionName := "candidate_vmul_42"
  let candidate_vdiv_4_ptr : RegionName := "candidate_vdiv_4"
  triton {
    r157_z = tl.arange($(rows))
    r157_value = (tl.load($(candidate_vmul_42_ptr) + ((((r157_z / $(32768)) % $(2)) * $(128)) + ((r157_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r157_value = r157_value.to(tl.float32)
    r157_value = tl.broadcast_to(r157_value, [$(rows)])
    tl.store($(candidate_vdiv_4_ptr) + r157_z, r157_value)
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
    (read0 : 256 ≤ b "candidate_vmul_42") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vdiv_4") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 810).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vmul_42" 256 (fun _ => fp negative32)) :
    MemoryAs (evaluate (profile rest) rows s).val "candidate_vdiv_4" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vdiv_4" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_42" 256 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 810).take 5) s t ∧
      MemoryAs t "candidate_vdiv_4" 65536 (fun _ => fp negative32) := by
  let t := evaluate (profile rest) 65536 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe (profile rest) 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage810

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateRms
