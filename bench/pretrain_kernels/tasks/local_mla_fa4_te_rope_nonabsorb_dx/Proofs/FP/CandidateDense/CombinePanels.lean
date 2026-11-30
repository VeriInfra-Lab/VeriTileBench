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

namespace Stage538

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_12_ptr : RegionName := "candidate_vbmm_12"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  triton {
    r104_z = tl.arange($(rows))
    r104_value = tl.where(((((r104_z / $(1024)) % $(256)) >= $(0)) & (((r104_z / $(1024)) % $(256)) < $(128)) & ((((r104_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vbmm_12_ptr) + ((((((((r104_z / $(128)) % $(8)) * $(16384)) + ((((r104_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r104_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r104_z / $(128)) % $(8)) * $(128)) + (((r104_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r104_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r104_value = r104_value.to(tl.bfloat16)
    r104_value = tl.broadcast_to(r104_value, [$(rows)])
    tl.store($(candidate_vslice_backward_3_ptr) + r104_z, r104_value)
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
    (read0 : 131072 ≤ b "candidate_vbmm_12") (rowsFit : rows ≤ 262144) (write : rows ≤ b "candidate_vslice_backward_3") :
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
    (code 262144).surfaceBody = (Kernels.candidate.surfaceBody.drop 538).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 538).take 5) s t := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 262144)  (mem0 : MemoryAs s "candidate_vbmm_12" 131072 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_3" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_3" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 131072) :
      (s.mem "candidate_vbmm_12" off).read .bf16 =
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
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_12" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 538).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_3" 262144 (fun _ => bf plus16) := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 262144 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage538

namespace Stage543

def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  triton {
    r105_z = tl.arange($(rows))
    r105_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r105_z / $(1024)) % $(256)) * $(1024)) + (((r105_z / $(128)) % $(8)) * $(128)) + (r105_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_3_ptr) + ((((r105_z / $(1024)) % $(256)) * $(1024)) + (((r105_z / $(128)) % $(8)) * $(128)) + (r105_z % $(128))), dtype=tl.bfloat16))
    r105_value = r105_value.to(tl.bfloat16)
    r105_value = tl.broadcast_to(r105_value, [$(rows)])
    tl.store($(candidate_vadd_8_ptr) + r105_z, r105_value)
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
    (read0 : 262144 ≤ b "candidate_vslice_backward") (read1 : 262144 ≤ b "candidate_vslice_backward_3") (rowsFit : rows ≤ 262144) (write : rows ≤ b "candidate_vadd_8") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 262144).surfaceBody = (Kernels.candidate.surfaceBody.drop 543).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 543).take 5) s t := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 262144) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward" 262144 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_3" 262144 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_8" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_8" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 262144) :
      (s.mem "candidate_vslice_backward" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have word1 (off : Nat) (inside : off < 262144) :
      (s.mem "candidate_vslice_backward_3" off).read .bf16 =
        store16 plus16 := by
    rw [mem1 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, word1, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self, addZero]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward" 262144 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_3" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 543).take 5) s t ∧
      MemoryAs t "candidate_vadd_8" 262144 (fun _ => bf plus16) := by
  let t := evaluate rest 262144 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 262144).surfaceBody s t.val :=
    ⟨t.property, safe rest 262144 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 262144 (Nat.le_refl _) addZero mem0 mem1⟩

#axiomsClean execute_zero
end Stage543

namespace Stage548

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_14_ptr : RegionName := "candidate_vbmm_14"
  let candidate_vto_copy_38_ptr : RegionName := "candidate_vto_copy_38"
  triton {
    r106_z = tl.arange($(rows))
    r106_value = tl.load($(candidate_vbmm_14_ptr) + ((((r106_z / $(24576)) % $(8)) * $(24576)) + ((r106_z % $(192)) * $(128)) + ((r106_z / $(192)) % $(128))), dtype=tl.float32)
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(rows)])
    tl.store($(candidate_vto_copy_38_ptr) + r106_z, r106_value)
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
    (read0 : 196608 ≤ b "candidate_vbmm_14") (rowsFit : rows ≤ 196608) (write : rows ≤ b "candidate_vto_copy_38") :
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
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 548).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 548).take 5) s t := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 196608)  (mem0 : MemoryAs s "candidate_vbmm_14" 196608 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_38" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_38" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vbmm_14" off).read .real =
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
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_14" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 548).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_38" 196608 (fun _ => bf plus16) := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 196608 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage548

namespace Stage553

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_38_ptr : RegionName := "candidate_vto_copy_38"
  let candidate_vslice_backward_4_ptr : RegionName := "candidate_vslice_backward_4"
  triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.where(((((r107_z / $(1536)) % $(256)) >= $(0)) & (((r107_z / $(1536)) % $(256)) < $(128)) & ((((r107_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_38_ptr) + ((((r107_z / $(192)) % $(8)) * $(24576)) + (((((r107_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r107_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r107_value = r107_value.to(tl.bfloat16)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(candidate_vslice_backward_4_ptr) + r107_z, r107_value)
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
    (read0 : 196608 ≤ b "candidate_vto_copy_38") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vslice_backward_4") :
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
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 553).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 553).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216)  (mem0 : MemoryAs s "candidate_vto_copy_38" 196608 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_4" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_4" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vto_copy_38" off).read .bf16 =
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
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vto_copy_38" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 553).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_4" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage553

namespace Stage558

def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vslice_backward_4_ptr : RegionName := "candidate_vslice_backward_4"
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  triton {
    r108_z = tl.arange($(rows))
    r108_value = (tl.load($(candidate_vslice_backward_1_ptr) + ((((r108_z / $(1536)) % $(256)) * $(1536)) + (((r108_z / $(192)) % $(8)) * $(192)) + (r108_z % $(192))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_4_ptr) + ((((r108_z / $(1536)) % $(256)) * $(1536)) + (((r108_z / $(192)) % $(8)) * $(192)) + (r108_z % $(192))), dtype=tl.bfloat16))
    r108_value = r108_value.to(tl.bfloat16)
    r108_value = tl.broadcast_to(r108_value, [$(rows)])
    tl.store($(candidate_vadd_9_ptr) + r108_z, r108_value)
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
    (read0 : 393216 ≤ b "candidate_vslice_backward_1") (read1 : 393216 ≤ b "candidate_vslice_backward_4") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vadd_9") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 558).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 558).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward_1" 393216 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_4" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_9" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_9" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 393216) :
      (s.mem "candidate_vslice_backward_1" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have word1 (off : Nat) (inside : off < 393216) :
      (s.mem "candidate_vslice_backward_4" off).read .bf16 =
        store16 plus16 := by
    rw [mem1 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, word1, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self, addZero]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward_1" 393216 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_4" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 558).take 5) s t ∧
      MemoryAs t "candidate_vadd_9" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) addZero mem0 mem1⟩

#axiomsClean execute_zero
end Stage558

namespace Stage563

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_15_ptr : RegionName := "candidate_vbmm_15"
  let candidate_vto_copy_39_ptr : RegionName := "candidate_vto_copy_39"
  triton {
    r109_z = tl.arange($(rows))
    r109_value = tl.load($(candidate_vbmm_15_ptr) + ((((r109_z / $(24576)) % $(8)) * $(24576)) + (((r109_z / $(192)) % $(128)) * $(192)) + (r109_z % $(192))), dtype=tl.float32)
    r109_value = r109_value.to(tl.bfloat16)
    r109_value = tl.broadcast_to(r109_value, [$(rows)])
    tl.store($(candidate_vto_copy_39_ptr) + r109_z, r109_value)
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
    (read0 : 196608 ≤ b "candidate_vbmm_15") (rowsFit : rows ≤ 196608) (write : rows ≤ b "candidate_vto_copy_39") :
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
    (code 196608).surfaceBody = (Kernels.candidate.surfaceBody.drop 563).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 563).take 5) s t := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 196608)  (mem0 : MemoryAs s "candidate_vbmm_15" 196608 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vto_copy_39" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_39" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vbmm_15" off).read .real =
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
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vbmm_15" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 563).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_39" 196608 (fun _ => bf plus16) := by
  let t := evaluate rest 196608 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 196608).surfaceBody s t.val :=
    ⟨t.property, safe rest 196608 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 196608 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage563

namespace Stage568

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_39_ptr : RegionName := "candidate_vto_copy_39"
  let candidate_vslice_backward_5_ptr : RegionName := "candidate_vslice_backward_5"
  triton {
    r110_z = tl.arange($(rows))
    r110_value = tl.where(((((r110_z / $(1536)) % $(256)) >= $(0)) & (((r110_z / $(1536)) % $(256)) < $(128)) & ((((r110_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_39_ptr) + ((((r110_z / $(192)) % $(8)) * $(24576)) + (((((r110_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r110_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(rows)])
    tl.store($(candidate_vslice_backward_5_ptr) + r110_z, r110_value)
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
    (read0 : 196608 ≤ b "candidate_vto_copy_39") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vslice_backward_5") :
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
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 568).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 568).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216)  (mem0 : MemoryAs s "candidate_vto_copy_39" 196608 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vslice_backward_5" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_5" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 196608) :
      (s.mem "candidate_vto_copy_39" off).read .bf16 =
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
theorem execute_zero (rest : Algebra Word) (s : State Word)  (mem0 : MemoryAs s "candidate_vto_copy_39" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 568).take 5) s t ∧
      MemoryAs t "candidate_vslice_backward_5" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) mem0⟩

#axiomsClean execute_zero
end Stage568

namespace Stage573

def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  let candidate_vslice_backward_5_ptr : RegionName := "candidate_vslice_backward_5"
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  triton {
    r111_z = tl.arange($(rows))
    r111_value = (tl.load($(candidate_vslice_backward_2_ptr) + ((((r111_z / $(1536)) % $(256)) * $(1536)) + (((r111_z / $(192)) % $(8)) * $(192)) + (r111_z % $(192))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_5_ptr) + ((((r111_z / $(1536)) % $(256)) * $(1536)) + (((r111_z / $(192)) % $(8)) * $(192)) + (r111_z % $(192))), dtype=tl.bfloat16))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(candidate_vadd_10_ptr) + r111_z, r111_value)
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
    (read0 : 393216 ≤ b "candidate_vslice_backward_2") (read1 : 393216 ≤ b "candidate_vslice_backward_5") (rowsFit : rows ≤ 393216) (write : rows ≤ b "candidate_vadd_10") :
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 393216).surfaceBody = (Kernels.candidate.surfaceBody.drop 573).take 5 := rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 573).take 5) s t := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fit : rows ≤ 393216) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward_2" 393216 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_5" 393216 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest rows s).val "candidate_vadd_10" rows (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_10" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  have word0 (off : Nat) (inside : off < 393216) :
      (s.mem "candidate_vslice_backward_2" off).read .bf16 =
        store16 plus16 := by
    rw [mem0 off inside, read_bf]
  have word1 (off : Nat) (inside : off < 393216) :
      (s.mem "candidate_vslice_backward_5" off).read .bf16 =
        store16 plus16 := by
    rw [mem1 off inside, read_bf]
  have narrow (p : Option ComputeDType) : (model rest).cast p .real .bf16
      (VeriTile.Triton.FP.PermutePair.store32 zero32) = store16 plus16 := by
    change store16 (FP.cast .bf16 .ieeeValue zero32) = _
    exact congrArg store16 (by decide +kernel)
  have same (p : Option ComputeDType) : (model rest).cast p .bf16 .bf16
      (store16 plus16) = store16 plus16 := rfl
  simp (disch := omega) only [word0, word1, read_bf, read_fp, canonical_fp32_load,
    (mapped_literals rest none).2.2.2.2.2.2.2.2.2, narrow, same, ite_self, addZero]
  try rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_zero (rest : Algebra Word) (s : State Word) (addZero : ∀ p, (model rest).binary p .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16) (mem0 : MemoryAs s "candidate_vslice_backward_2" 393216 (fun _ => bf plus16)) (mem1 : MemoryAs s "candidate_vslice_backward_5" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds
      ((Kernels.candidate.surfaceBody.drop 573).take 5) s t ∧
      MemoryAs t "candidate_vadd_10" 393216 (fun _ => bf plus16) := by
  let t := evaluate rest 393216 s
  have ran : Trace (machine rest) BufferBounds.bounds (code 393216).surfaceBody s t.val :=
    ⟨t.property, safe rest 393216 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, words rest s 393216 (Nat.le_refl _) addZero mem0 mem1⟩

#axiomsClean execute_zero
end Stage573

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateDense
