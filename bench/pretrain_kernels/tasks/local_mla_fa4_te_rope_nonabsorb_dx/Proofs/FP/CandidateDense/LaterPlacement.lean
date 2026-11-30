import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (model mapped_literals canonical_fp32_load MemoryAs sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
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
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev machine := model

namespace Stage472

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_8_ptr : RegionName := "candidate_vbmm_8"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(((((r91_z / $(1024)) % $(256)) >= $(128)) & (((r91_z / $(1024)) % $(256)) < $(256)) & ((((r91_z / $(1024)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vbmm_8_ptr) + ((((((((r91_z / $(128)) % $(8)) * $(16384)) + ((((r91_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r91_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r91_z / $(128)) % $(8)) * $(128)) + (((r91_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r91_value = r91_value.to(tl.bfloat16)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r91_z, r91_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "candidate_vbmm_8") (rowsFit : rows ≤ 262144) (write : rows ≤ b "candidate_vslice_backward") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 262144).surfaceBody = (Kernels.candidate.surfaceBody.drop 472).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 472).take 5) s t := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 262144)  (mem0 : MemoryAs s "candidate_vbmm_8" 131072 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 131072) :
      (s.mem "candidate_vbmm_8" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_8" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 472).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward" 262144 (fun _ => bf plus16) := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 262144 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage472

namespace Stage477

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_10_ptr : RegionName := "candidate_vbmm_10"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  triton {
    r92_z = tl.arange($(rows))
    r92_value = tl.load($(candidate_vbmm_10_ptr) + ((((r92_z / $(24576)) % $(8)) * $(24576)) + ((r92_z % $(192)) * $(128)) + ((r92_z / $(192)) % $(128))), dtype=tl.float32)
    r92_value = r92_value.to(tl.bfloat16)
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(candidate_vto_copy_35_ptr) + r92_z, r92_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 196608 ≤ b "candidate_vbmm_10") (rowsFit : rows ≤ 196608) (write : rows ≤ b "candidate_vto_copy_35") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 477).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 477).take 5) s t := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 196608)  (mem0 : MemoryAs s "candidate_vbmm_10" 196608 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_35" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_35" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vbmm_10" off).read .real =
        VeriTile.Triton.FP.PermutePair.store32 zero32 := by
    rw [mem0 off inside, read_fp]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_10" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 477).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_35" 196608 (fun _ => bf plus16) := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 196608 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage477

namespace Stage482

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r93_z = tl.arange($(rows))
    r93_value = tl.where(((((r93_z / $(1536)) % $(256)) >= $(128)) & (((r93_z / $(1536)) % $(256)) < $(256)) & ((((r93_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vto_copy_35_ptr) + ((((r93_z / $(192)) % $(8)) * $(24576)) + (((((r93_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r93_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r93_value = r93_value.to(tl.bfloat16)
    r93_value = tl.broadcast_to(r93_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r93_z, r93_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 196608 ≤ b "candidate_vto_copy_35") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vslice_backward_1") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 482).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 482).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216)  (mem0 : MemoryAs s "candidate_vto_copy_35" 196608 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_1" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_1" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vto_copy_35" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vto_copy_35" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 482).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_1" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage482

namespace Stage487

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_11_ptr : RegionName := "candidate_vbmm_11"
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  triton {
    r94_z = tl.arange($(rows))
    r94_value = tl.load($(candidate_vbmm_11_ptr) + ((((r94_z / $(24576)) % $(8)) * $(24576)) + (((r94_z / $(192)) % $(128)) * $(192)) + (r94_z % $(192))), dtype=tl.float32)
    r94_value = r94_value.to(tl.bfloat16)
    r94_value = tl.broadcast_to(r94_value, [$(rows)])
    tl.store($(candidate_vto_copy_36_ptr) + r94_z, r94_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 196608 ≤ b "candidate_vbmm_11") (rowsFit : rows ≤ 196608) (write : rows ≤ b "candidate_vto_copy_36") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 487).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 487).take 5) s t := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 196608)  (mem0 : MemoryAs s "candidate_vbmm_11" 196608 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_36" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_36" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vbmm_11" off).read .real =
        VeriTile.Triton.FP.PermutePair.store32 zero32 := by
    rw [mem0 off inside, read_fp]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_11" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 487).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_36" 196608 (fun _ => bf plus16) := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 196608 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage487

namespace Stage492

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = tl.where(((((r95_z / $(1536)) % $(256)) >= $(128)) & (((r95_z / $(1536)) % $(256)) < $(256)) & ((((r95_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vto_copy_36_ptr) + ((((r95_z / $(192)) % $(8)) * $(24576)) + (((((r95_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2_ptr) + r95_z, r95_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 196608 ≤ b "candidate_vto_copy_36") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vslice_backward_2") :
    Safety.traceSafeList (machine rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 492).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 492).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216)  (mem0 : MemoryAs s "candidate_vto_copy_36" 196608 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_2" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_2" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vto_copy_36" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vto_copy_36" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 492).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_2" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage492

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateDense
