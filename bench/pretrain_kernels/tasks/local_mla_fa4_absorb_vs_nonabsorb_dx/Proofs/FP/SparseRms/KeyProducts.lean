import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRms.KeyProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OverflowRow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseRms

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_dx
open VeriTile.Triton.FP.NonAbsorbWideScore (nan16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open local_mla_fa4_te_rope_absorb_fwd.OverflowRow (add_left_nan)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sum_real sum_fp32 bf fp read_fp read_bf one16 sixteen32 inverse16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 negative32 reduceSum)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open GradientModel (inverseCube thirtyTwo32 literal_half literal_negative_half literal_two
  literal_query_width literal_key_width negate narrow_zero)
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

private abbrev machine (rest : Algebra Word) := GradientModel.candidate rest

namespace At811
open local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage811 (code)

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
    (read0 : 131072 ≤ b "candidate_vadd_14") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vto_copy_52") :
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
    (code 131072).surfaceBody = (local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 811).take 5 := rfl

private theorem read_zero (rest : Algebra Word) (rows : Nat) (hasRows : 0 < rows) (s : State Word) (first : s.mem "candidate_vadd_14" 0 = bf nan16) :
    (evaluate rest rows s).val.mem "candidate_vto_copy_52" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "candidate_vto_copy_52" _ _ 0 hasRows]
  simp only [Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    GradientModel.fp32_load, GradientModel.fp32_cast, GradientModel.widen, GradientModel.multiply,
    GradientModel.add, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  rw [first]
  simp only [read_bf, read_fp, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  rfl

attribute [local irreducible] evaluate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (first : s.mem "candidate_vadd_14" 0 = bf nan16) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 811).take 5) s t ∧ t.mem "candidate_vto_copy_52" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have walk : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin walk source, read_zero rest 131072 (by decide) s first⟩

#axiomsClean execute
end At811

namespace At816
open local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage816 (code)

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
    (read0 : 131072 ≤ b "candidate_vto_copy_52") (read1 : 512 ≤ b "candidate_vto_copy_4") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_41") :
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
    (code 131072).surfaceBody = (local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 816).take 5 := rfl

private theorem read_zero (rest : Algebra Word) (rows : Nat) (hasRows : 0 < rows) (s : State Word) (first : s.mem "candidate_vto_copy_52" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "candidate_vmul_41" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_41" _ _ 0 hasRows]
  simp only [Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    GradientModel.fp32_load, GradientModel.fp32_cast, GradientModel.widen, GradientModel.multiply,
    GradientModel.add, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  rw [first]
  simp only [read_bf, read_fp, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  exact congrArg fp (product_left _)

attribute [local irreducible] evaluate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (first : s.mem "candidate_vto_copy_52" 0 = fp nan32) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 816).take 5) s t ∧ t.mem "candidate_vmul_41" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have walk : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin walk source, read_zero rest 131072 (by decide) s first⟩

#axiomsClean execute
end At816

namespace At821
open local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage821 (code)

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
    (read0 : 131072 ≤ b "candidate_vmul_41") (read1 : 131072 ≤ b "candidate_vto_copy_18") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_42") :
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
    (code 131072).surfaceBody = (local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 821).take 5 := rfl

attribute [local irreducible] evaluate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 821).take 5) s t := by
  let t := evaluate rest 131072 s
  have walk : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin walk source⟩

#axiomsClean execute
end At821

namespace At826
open local_mla_fa4_hd256_absorb_dx.CandidateRms.Stage826 (code)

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
    (read0 : 131072 ≤ b "candidate_vmul_41") (read1 : 256 ≤ b "candidate_vrsqrt_1") (rowsFit : rows ≤ 131072) (write : rows ≤ b "candidate_vmul_43") :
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
    (code 131072).surfaceBody = (local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 826).take 5 := rfl

private theorem read_zero (rest : Algebra Word) (rows : Nat) (hasRows : 0 < rows) (s : State Word) (first : s.mem "candidate_vmul_41" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "candidate_vmul_43" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_43" _ _ 0 hasRows]
  simp only [Fin.val_mk, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add,
    GradientModel.fp32_load, GradientModel.fp32_cast, GradientModel.widen, GradientModel.multiply,
    GradientModel.add, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  rw [first]
  simp only [read_bf, read_fp, GradientModel.word_fp32, RotaryArithmetic.word_bf16]
  exact congrArg fp (product_left _)

attribute [local irreducible] evaluate local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (first : s.mem "candidate_vmul_41" 0 = fp nan32) :
    ∃ t, Trace (machine rest) WitnessInput.bounds
      ((local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 826).take 5) s t ∧ t.mem "candidate_vmul_43" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have walk : Trace (machine rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin walk source, read_zero rest 131072 (by decide) s first⟩

#axiomsClean execute
end At826

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseRms
