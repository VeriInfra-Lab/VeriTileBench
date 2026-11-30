import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.RotaryArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense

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
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate bf16_add bf16_negate)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev machine := local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.machine

namespace Stage741

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vmul_37_ptr : RegionName := "candidate_vmul_37"
  triton {
    r146_z = tl.arange($(rows))
    r146_value = (tl.load($(candidate_vcat_7_ptr) + ((((r146_z / $(32768)) % $(2)) * $(196608)) + (((r146_z / $(32)) % $(128)) * $(1536)) + (((r146_z / $(4096)) % $(8)) * $(192)) + (r146_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r146_value = r146_value.to(tl.bfloat16)
    r146_value = tl.broadcast_to(r146_value, [$(rows)])
    tl.store($(candidate_vmul_37_ptr) + r146_z, r146_value)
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
    (read0 : 393216 ≤ b "candidate_vcat_7") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_37") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 741).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 741).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_37" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_37" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.neg, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_one,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_bf16,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.word_bf16, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_negative_zero,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_zeros, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 741).take 5) s t ∧
      MemoryAs t "candidate_vmul_37" 65536 (fun _ => bf plus16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage741

namespace Stage746

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  triton {
    r147_z = tl.arange($(rows))
    r147_value = (tl.load($(candidate_vcat_7_ptr) + ((((r147_z / $(32768)) % $(2)) * $(196608)) + (((r147_z / $(32)) % $(128)) * $(1536)) + (((r147_z / $(4096)) % $(8)) * $(192)) + (r147_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r147_value = r147_value.to(tl.bfloat16)
    r147_value = tl.broadcast_to(r147_value, [$(rows)])
    tl.store($(candidate_vmul_38_ptr) + r147_z, r147_value)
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
    (read0 : 393216 ≤ b "candidate_vcat_7") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_38") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 746).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 746).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_38" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_38" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.neg, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_one,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_bf16,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.word_bf16, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_negative_zero,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_zeros, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 746).take 5) s t ∧
      MemoryAs t "candidate_vmul_38" 65536 (fun _ => bf plus16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage746

namespace Stage751

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r148_z = tl.arange($(rows))
    r148_value = -tl.load($(candidate_vcat_7_ptr) + ((((r148_z / $(32768)) % $(2)) * $(196608)) + (((r148_z / $(32)) % $(128)) * $(1536)) + (((r148_z / $(4096)) % $(8)) * $(192)) + (r148_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r148_value = r148_value.to(tl.bfloat16)
    r148_value = tl.broadcast_to(r148_value, [$(rows)])
    tl.store($(candidate_vneg_1_ptr) + r148_z, r148_value)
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
    (read0 : 393216 ≤ b "candidate_vcat_7") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vneg_1") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 751).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 751).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vneg_1" rows (fun _ => bf minus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vneg_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.neg, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_one,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_bf16,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.word_bf16, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_negative_zero,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_zeros, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 751).take 5) s t ∧
      MemoryAs t "candidate_vneg_1" 65536 (fun _ => bf minus16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage751

namespace Stage766

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vmul_40_ptr : RegionName := "candidate_vmul_40"
  triton {
    r151_z = tl.arange($(rows))
    r151_value = (tl.load($(candidate_vcat_7_ptr) + ((((r151_z / $(32768)) % $(2)) * $(196608)) + (((r151_z / $(32)) % $(128)) * $(1536)) + (((r151_z / $(4096)) % $(8)) * $(192)) + (r151_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r151_value = r151_value.to(tl.bfloat16)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(candidate_vmul_40_ptr) + r151_z, r151_value)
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
    (read0 : 393216 ≤ b "candidate_vcat_7") (rowsFit : rows ≤ 65536) (write : rows ≤ b "candidate_vmul_40") :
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
    (code 65536).surfaceBody = (Kernels.candidate.surfaceBody.drop 766).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 766).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 65536) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmul_40" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_40" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  unfold MemoryAs at mem0
  simp (disch := omega) only [mem0, read_bf, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.neg, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.literal_one,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.cast_bf16,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.word_bf16, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_zero, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_one, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.mul_negative_zero,
    local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_zeros, local_mla_fa4_hd256_absorb_dx.RotaryArithmetic.add_signed_zeros, if_true, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (mem0 : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 766).take 5) s t ∧
      MemoryAs t "candidate_vmul_40" 65536 (fun _ => bf plus16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (machine rest) WitnessBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s WitnessBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 65536 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage766

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDense
