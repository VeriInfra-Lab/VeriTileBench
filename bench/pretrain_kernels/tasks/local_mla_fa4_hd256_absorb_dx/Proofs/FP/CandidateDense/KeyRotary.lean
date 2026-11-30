import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.RotaryArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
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

private abbrev machine := RotaryArithmetic.machine

namespace Stage706

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_33_ptr : RegionName := "candidate_vmul_33"
  triton {
    r139_z = tl.arange($(rows))
    r139_value = (tl.load($(candidate_vsum_3_ptr) + ((((r139_z / $(4096)) % $(2)) * $(8192)) + (((r139_z / $(32)) % $(128)) * $(64)) + (r139_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r139_value = r139_value.to(tl.bfloat16)
    r139_value = tl.broadcast_to(r139_value, [$(rows)])
    tl.store($(candidate_vmul_33_ptr) + r139_z, r139_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 16384 ≤ b "candidate_vsum_3") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vmul_33") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 706).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 706).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_33" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_33" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 706).take 5) s t ∧
      MemoryAs t "candidate_vmul_33" 8192 (fun _ => bf plus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage706

namespace Stage711

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_34_ptr : RegionName := "candidate_vmul_34"
  triton {
    r140_z = tl.arange($(rows))
    r140_value = (tl.load($(candidate_vsum_3_ptr) + ((((r140_z / $(4096)) % $(2)) * $(8192)) + (((r140_z / $(32)) % $(128)) * $(64)) + (r140_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r140_value = r140_value.to(tl.bfloat16)
    r140_value = tl.broadcast_to(r140_value, [$(rows)])
    tl.store($(candidate_vmul_34_ptr) + r140_z, r140_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 16384 ≤ b "candidate_vsum_3") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vmul_34") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 711).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 711).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_34" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_34" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 711).take 5) s t ∧
      MemoryAs t "candidate_vmul_34" 8192 (fun _ => bf plus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage711

namespace Stage716

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r141_z = tl.arange($(rows))
    r141_value = -tl.load($(candidate_vsum_3_ptr) + ((((r141_z / $(4096)) % $(2)) * $(8192)) + (((r141_z / $(32)) % $(128)) * $(64)) + (r141_z % $(32))), dtype=tl.bfloat16)
    r141_value = r141_value.to(tl.bfloat16)
    r141_value = tl.broadcast_to(r141_value, [$(rows)])
    tl.store($(candidate_vneg_ptr) + r141_z, r141_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 16384 ≤ b "candidate_vsum_3") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vneg") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 716).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 716).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vneg" rows (fun _ => bf minus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vneg" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 716).take 5) s t ∧
      MemoryAs t "candidate_vneg" 8192 (fun _ => bf minus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage716

namespace Stage721

def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  triton {
    r142_z = tl.arange($(rows))
    r142_value = (tl.load($(candidate_vneg_ptr) + ((((r142_z / $(4096)) % $(2)) * $(4096)) + (((r142_z / $(32)) % $(128)) * $(32)) + (r142_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r142_value = r142_value.to(tl.bfloat16)
    r142_value = tl.broadcast_to(r142_value, [$(rows)])
    tl.store($(candidate_vmul_35_ptr) + r142_z, r142_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 8192 ≤ b "candidate_vneg") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vmul_35") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 721).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 721).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vneg" 8192 (fun _ => bf minus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_35" rows (fun _ => bf minus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_35" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vneg" 8192 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 721).take 5) s t ∧
      MemoryAs t "candidate_vmul_35" 8192 (fun _ => bf minus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage721

namespace Stage726

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_34_ptr : RegionName := "candidate_vmul_34"
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  triton {
    r143_z = tl.arange($(rows))
    r143_value = (tl.load($(candidate_vmul_34_ptr) + ((((r143_z / $(4096)) % $(2)) * $(4096)) + (((r143_z / $(32)) % $(128)) * $(32)) + (r143_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_35_ptr) + ((((r143_z / $(4096)) % $(2)) * $(4096)) + (((r143_z / $(32)) % $(128)) * $(32)) + (r143_z % $(32))), dtype=tl.bfloat16))
    r143_value = r143_value.to(tl.bfloat16)
    r143_value = tl.broadcast_to(r143_value, [$(rows)])
    tl.store($(candidate_vadd_15_ptr) + r143_z, r143_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 8192 ≤ b "candidate_vmul_34") (read1 : 8192 ≤ b "candidate_vmul_35") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vadd_15") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 726).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 726).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vmul_34" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_35" 8192 (fun _ => bf minus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_15" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_15" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_34" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_35" 8192 (fun _ => bf minus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 726).take 5) s t ∧
      MemoryAs t "candidate_vadd_15" 8192 (fun _ => bf plus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute_zero
end Stage726

namespace Stage731

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_36_ptr : RegionName := "candidate_vmul_36"
  triton {
    r144_z = tl.arange($(rows))
    r144_value = (tl.load($(candidate_vsum_3_ptr) + ((((r144_z / $(4096)) % $(2)) * $(8192)) + (((r144_z / $(32)) % $(128)) * $(64)) + (r144_z % $(32))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r144_value = r144_value.to(tl.bfloat16)
    r144_value = tl.broadcast_to(r144_value, [$(rows)])
    tl.store($(candidate_vmul_36_ptr) + r144_z, r144_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 16384 ≤ b "candidate_vsum_3") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vmul_36") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 731).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 731).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_36" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_36" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 731).take 5) s t ∧
      MemoryAs t "candidate_vmul_36" 8192 (fun _ => bf plus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage731

namespace Stage736

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_33_ptr : RegionName := "candidate_vmul_33"
  let candidate_vmul_36_ptr : RegionName := "candidate_vmul_36"
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  triton {
    r145_z = tl.arange($(rows))
    r145_value = (tl.load($(candidate_vmul_33_ptr) + ((((r145_z / $(4096)) % $(2)) * $(4096)) + (((r145_z / $(32)) % $(128)) * $(32)) + (r145_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_36_ptr) + ((((r145_z / $(4096)) % $(2)) * $(4096)) + (((r145_z / $(32)) % $(128)) * $(32)) + (r145_z % $(32))), dtype=tl.bfloat16))
    r145_value = r145_value.to(tl.bfloat16)
    r145_value = tl.broadcast_to(r145_value, [$(rows)])
    tl.store($(candidate_vadd_16_ptr) + r145_z, r145_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 8192 ≤ b "candidate_vmul_33") (read1 : 8192 ≤ b "candidate_vmul_36") (rowsFit : rows ≤ 8192) (write : rows ≤ b "candidate_vadd_16") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, machine, backend, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 8192).surfaceBody = (Kernels.candidate.surfaceBody.drop 736).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 736).take 5) s t := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 8192) (mem0 : MemoryAs s "candidate_vmul_33" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_36" 8192 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_16" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_16" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0 mem1
  simp (disch := omega) only [mem0, mem1, read_bf, RotaryArithmetic.add, RotaryArithmetic.mul,
    RotaryArithmetic.neg, RotaryArithmetic.literal_zero, RotaryArithmetic.literal_one,
    RotaryArithmetic.cast_zero, RotaryArithmetic.cast_one, RotaryArithmetic.cast_bf16,
    RotaryArithmetic.word_bf16, RotaryArithmetic.mul_zero, RotaryArithmetic.mul_one, RotaryArithmetic.mul_negative_zero,
    RotaryArithmetic.add_zeros, RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vmul_33" 8192 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vmul_36" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 736).take 5) s t ∧
      MemoryAs t "candidate_vadd_16" 8192 (fun _ => bf plus16) := by
  let t := evaluate rest 8192 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 8192).surfaceBody s t.val :=
    ⟨t.property, safe rest 8192 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 8192 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute_zero
end Stage736

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateDense
