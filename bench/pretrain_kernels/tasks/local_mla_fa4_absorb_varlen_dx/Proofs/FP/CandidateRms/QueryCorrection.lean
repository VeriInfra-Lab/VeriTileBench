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


namespace Stage1193

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_60_ptr : RegionName := "candidate_vmul_60"
  let candidate_vpow_6_ptr : RegionName := "candidate_vpow_6"
  let candidate_vmul_61_ptr : RegionName := "candidate_vmul_61"
  triton {
    r235_z = tl.arange($(rows))
    r235_value = (tl.load($(candidate_vmul_60_ptr) + r235_z, dtype=tl.float32) * tl.load($(candidate_vpow_6_ptr) + r235_z, dtype=tl.float32))
    r235_value = r235_value.to(tl.float32)
    r235_value = tl.broadcast_to(r235_value, [$(rows)])
    tl.store($(candidate_vmul_61_ptr) + r235_z, r235_value)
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
    (read0 : 128 ≤ b "candidate_vmul_60") (read1 : 128 ≤ b "candidate_vpow_6") (rowsFit : rows ≤ 128) (write : rows ≤ b "candidate_vmul_61") :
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
    (code 128).surfaceBody = (Kernels.candidate.surfaceBody.drop 1193).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 128) (mem0 : MemoryAs s "candidate_vmul_60" 128 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_6" 128 (fun _ => fp inverseCube)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_61" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_61" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_60" 128 (fun _ => fp negative32)) (mem1 : MemoryAs s "candidate_vpow_6" 128 (fun _ => fp inverseCube)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1193).take 5) s t ∧
      MemoryAs t "candidate_vmul_61" 128 (fun _ => fp negative32) := by
  let t := evaluate rest 128 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 128).surfaceBody s t.val :=
    ⟨t.property, safe rest 128 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 128 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute
end Stage1193

namespace Stage1198

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_61_ptr : RegionName := "candidate_vmul_61"
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  triton {
    r236_z = tl.arange($(rows))
    r236_value = (tl.load($(candidate_vmul_61_ptr) + ((r236_z / $(256)) % $(128)), dtype=tl.float32) / 256.0)
    r236_value = r236_value.to(tl.float32)
    r236_value = tl.broadcast_to(r236_value, [$(rows)])
    tl.store($(candidate_vdiv_2_ptr) + r236_z, r236_value)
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
    (read0 : 128 ≤ b "candidate_vmul_61") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vdiv_2") :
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
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1198).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vmul_61" 128 (fun _ => fp negative32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vdiv_2" rows (fun _ => fp negative32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vdiv_2" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_61" 128 (fun _ => fp negative32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1198).take 5) s t ∧
      MemoryAs t "candidate_vdiv_2" 32768 (fun _ => fp negative32) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1198

namespace Stage1203

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vpow_7_ptr : RegionName := "candidate_vpow_7"
  triton {
    r237_z = tl.arange($(rows))
    r237_value = ((tl.load($(candidate_vto_copy_18_ptr) + ((((r237_z / $(256)) % $(128)) * $(256)) + (r237_z % $(256))), dtype=tl.float32)))
    r237_value = r237_value.to(tl.float32)
    r237_value = tl.broadcast_to(r237_value, [$(rows)])
    tl.store($(candidate_vpow_7_ptr) + r237_z, r237_value)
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
    (read0 : 32768 ≤ b "candidate_vto_copy_18") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vpow_7") :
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
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1203).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vto_copy_18" 32768 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vpow_7" rows (fun _ => fp sixteen32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vpow_7" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vto_copy_18" 32768 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1203).take 5) s t ∧
      MemoryAs t "candidate_vpow_7" 32768 (fun _ => fp sixteen32) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1203

namespace Stage1208

def code (rows : Nat) : ComputeKernel :=
  let candidate_vpow_7_ptr : RegionName := "candidate_vpow_7"
  let candidate_vmul_62_ptr : RegionName := "candidate_vmul_62"
  triton {
    r238_z = tl.arange($(rows))
    r238_value = (tl.load($(candidate_vpow_7_ptr) + ((((r238_z / $(256)) % $(128)) * $(256)) + (r238_z % $(256))), dtype=tl.float32) * 2.0)
    r238_value = r238_value.to(tl.float32)
    r238_value = tl.broadcast_to(r238_value, [$(rows)])
    tl.store($(candidate_vmul_62_ptr) + r238_z, r238_value)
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
    (read0 : 32768 ≤ b "candidate_vpow_7") (rowsFit : rows ≤ 32768) (write : rows ≤ b "candidate_vmul_62") :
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
    (code 32768).surfaceBody = (Kernels.candidate.surfaceBody.drop 1208).take 5 := rfl


private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 32768) (mem0 : MemoryAs s "candidate_vpow_7" 32768 (fun _ => fp sixteen32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_62" rows (fun _ => fp thirtyTwo32) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_62" _ _ i live]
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
theorem execute (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vpow_7" 32768 (fun _ => fp sixteen32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 1208).take 5) s t ∧
      MemoryAs t "candidate_vmul_62" 32768 (fun _ => fp thirtyTwo32) := by
  let t := evaluate rest 32768 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 32768).surfaceBody s t.val :=
    ⟨t.property, safe rest 32768 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 32768 (Nat.le_refl _) mem0⟩

#axiomsClean execute
end Stage1208

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateRms
