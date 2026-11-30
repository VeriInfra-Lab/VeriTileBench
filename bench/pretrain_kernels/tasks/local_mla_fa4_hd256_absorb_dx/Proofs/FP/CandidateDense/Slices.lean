import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.RotaryArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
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
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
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

namespace Stage776

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r153_z = tl.arange($(rows))
    r153_value = tl.where((((r153_z % $(64)) >= $(1)) & ((r153_z % $(64)) < $(64)) & (((r153_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_15_ptr) + ((((r153_z / $(8192)) % $(2)) * $(4096)) + (((r153_z / $(64)) % $(128)) * $(32)) + ((((r153_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r153_value = r153_value.to(tl.bfloat16)
    r153_value = tl.broadcast_to(r153_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r153_z, r153_value)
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
    (read0 : 8192 ≤ b "candidate_vadd_15") (rowsFit : rows ≤ 16384) (write : rows ≤ b "candidate_vslice_backward") :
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
    (code 16384).surfaceBody = (Kernels.candidate.surfaceBody.drop 776).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 776).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 16384) (mem0 : MemoryAs s "candidate_vadd_15" 8192 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_15" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 776).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward" 16384 (fun _ => bf plus16) := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 16384 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage776

namespace Stage781

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r154_z = tl.arange($(rows))
    r154_value = tl.where((((r154_z % $(64)) >= $(0)) & ((r154_z % $(64)) < $(64)) & (((r154_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_16_ptr) + ((((r154_z / $(8192)) % $(2)) * $(4096)) + (((r154_z / $(64)) % $(128)) * $(32)) + ((((r154_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r154_value = r154_value.to(tl.bfloat16)
    r154_value = tl.broadcast_to(r154_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r154_z, r154_value)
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
    (read0 : 8192 ≤ b "candidate_vadd_16") (rowsFit : rows ≤ 16384) (write : rows ≤ b "candidate_vslice_backward_1") :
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
    (code 16384).surfaceBody = (Kernels.candidate.surfaceBody.drop 781).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 781).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 16384) (mem0 : MemoryAs s "candidate_vadd_16" 8192 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_1" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_1" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_16" 8192 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 781).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_1" 16384 (fun _ => bf plus16) := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 16384 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage781

namespace Stage786

def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_19_ptr : RegionName := "candidate_vadd_19"
  triton {
    r155_z = tl.arange($(rows))
    r155_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r155_z / $(8192)) % $(2)) * $(8192)) + (((r155_z / $(64)) % $(128)) * $(64)) + (r155_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r155_z / $(8192)) % $(2)) * $(8192)) + (((r155_z / $(64)) % $(128)) * $(64)) + (r155_z % $(64))), dtype=tl.bfloat16))
    r155_value = r155_value.to(tl.bfloat16)
    r155_value = tl.broadcast_to(r155_value, [$(rows)])
    tl.store($(candidate_vadd_19_ptr) + r155_z, r155_value)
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
    (read0 : 16384 ≤ b "candidate_vslice_backward") (read1 : 16384 ≤ b "candidate_vslice_backward_1") (rowsFit : rows ≤ 16384) (write : rows ≤ b "candidate_vadd_19") :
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
    (code 16384).surfaceBody = (Kernels.candidate.surfaceBody.drop 786).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 786).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 16384) (mem0 : MemoryAs s "candidate_vslice_backward" 16384 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_1" 16384 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_19" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_19" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vslice_backward" 16384 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 786).take 5) s t ∧
      MemoryAs t "candidate_vadd_19" 16384 (fun _ => bf plus16) := by
  let t := evaluate rest 16384 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 16384 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute_zero
end Stage786

namespace Stage791

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = tl.where((((r156_z % $(64)) >= $(1)) & ((r156_z % $(64)) < $(64)) & (((r156_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_17_ptr) + ((((r156_z / $(65536)) % $(2)) * $(32768)) + (((r156_z / $(8192)) % $(8)) * $(4096)) + (((r156_z / $(64)) % $(128)) * $(32)) + ((((r156_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r156_value = r156_value.to(tl.bfloat16)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2_ptr) + r156_z, r156_value)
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
    (read0 : 65536 ≤ b "candidate_vadd_17") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vslice_backward_2") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 791).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 791).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vadd_17" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_2" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_2" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_17" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 791).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_2" 131072 (fun _ => bf plus16) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage791

namespace Stage796

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  triton {
    r157_z = tl.arange($(rows))
    r157_value = tl.where((((r157_z % $(64)) >= $(0)) & ((r157_z % $(64)) < $(64)) & (((r157_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_18_ptr) + ((((r157_z / $(65536)) % $(2)) * $(32768)) + (((r157_z / $(8192)) % $(8)) * $(4096)) + (((r157_z / $(64)) % $(128)) * $(32)) + ((((r157_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r157_value = r157_value.to(tl.bfloat16)
    r157_value = tl.broadcast_to(r157_value, [$(rows)])
    tl.store($(candidate_vslice_backward_3_ptr) + r157_z, r157_value)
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
    (read0 : 65536 ≤ b "candidate_vadd_18") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vslice_backward_3") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 796).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 796).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_3" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_3" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 796).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_3" 131072 (fun _ => bf plus16) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage796

namespace Stage801

def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    r158_z = tl.arange($(rows))
    r158_value = (tl.load($(candidate_vslice_backward_2_ptr) + ((((r158_z / $(65536)) % $(2)) * $(65536)) + (((r158_z / $(8192)) % $(8)) * $(8192)) + (((r158_z / $(64)) % $(128)) * $(64)) + (r158_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_3_ptr) + ((((r158_z / $(65536)) % $(2)) * $(65536)) + (((r158_z / $(8192)) % $(8)) * $(8192)) + (((r158_z / $(64)) % $(128)) * $(64)) + (r158_z % $(64))), dtype=tl.bfloat16))
    r158_value = r158_value.to(tl.bfloat16)
    r158_value = tl.broadcast_to(r158_value, [$(rows)])
    tl.store($(candidate_vadd_20_ptr) + r158_z, r158_value)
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
    (read0 : 131072 ≤ b "candidate_vslice_backward_2") (read1 : 131072 ≤ b "candidate_vslice_backward_3") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vadd_20") :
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
    (code 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 801).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 801).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 131072) (mem0 : MemoryAs s "candidate_vslice_backward_2" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_3" 131072 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_20" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_20" _ _ i live]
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
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vslice_backward_2" 131072 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_3" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 801).take 5) s t ∧
      MemoryAs t "candidate_vadd_20" 131072 (fun _ => bf plus16) := by
  let t := evaluate rest 131072 s
  have ran : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 131072 (Nat.le_refl _) mem0 mem1⟩

#axiomsClean execute_zero
end Stage801

namespace Stage806

private def plan : Plan :=
  ⟨"r159_z", "r159_value",
    (.map .lane (.remainder .lane 256)), 192,
    ⟨"candidate_vcat_7"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 1536))) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.quotient .lane 1536)) (.remainder .lane 256)) (.times .lane 2048)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 1536))) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.quotient .lane 192)) (.remainder .lane 8)) (.times .lane 256))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 1536))) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.remainder .lane 192))),
    ⟨"candidate_vadd_20"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 8192))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 256)) 192) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "candidate_vcat_11" 524288 = (Kernels.candidate.surfaceBody.drop 806).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) / 1536) % 256) * 2048) + (((((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) / 192) % 8) * 256)) + (((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) % 192)) < WitnessInput.bounds "candidate_vcat_7"
  have fit (a1 a2 a3 : Nat) : (((a1 % 256 * 2048) + (a2 % 8 * 256)) + a3 % 192) < 524288 := by omega
  exact (fit (((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) / 1536) (((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) / 192) ((((((i / 262144) % 2) * 196608) + (((i / 256) % 128) * 1536)) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0))).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change ((((((i / 262144) % 2) * 65536) + (((i / 32768) % 8) * 8192)) + (((i / 256) % 128) * 64)) + (((i % 256) - 192) % 64)) < WitnessInput.bounds "candidate_vadd_20"
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 65536) + (a2 % 8 * 8192)) + (a3 % 128 * 64)) + a4 % 64) < 131072 := by omega
  exact (fit (i / 262144) (i / 32768) (i / 256) ((i % 256) - 192)).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 806).take 5) s t := by
  obtain ⟨t, ran, _⟩ := SelectionStage.execute (machine rest) WitnessInput.bounds
    plan "candidate_vcat_11" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute

attribute [local irreducible] Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vcat_7" 524288 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vadd_20" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop 806).take 5) s t ∧
      MemoryAs t "candidate_vcat_11" 524288 (fun _ => bf plus16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (machine rest) WitnessInput.bounds
    plan "candidate_vcat_11" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, ?_⟩
  intro i hi
  refine (readback ⟨i,hi⟩).trans ?_
  simp only [Plan.words, Fin.val_mk]
  split
  · rw [show Region.cast plan.leftSource = "candidate_vcat_7" from rfl, first _ (left_fit i), read_bf]
    rfl
  · rw [show Region.cast plan.rightSource = "candidate_vadd_20" from rfl, second _ (right_fit i), read_bf]
    rfl

#axiomsClean execute_zero
end Stage806

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateDense
