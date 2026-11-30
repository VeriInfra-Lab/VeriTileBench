import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open VeriTile.Triton.FP.PermutePair (Word minus16 minus64 store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Stage552

def code (rows : Nat) : ComputeKernel :=
  let vmul_31_ptr : RegionName := "vmul_31"
  let vmul_35_ptr : RegionName := "vmul_35"
  let vadd_13_ptr : RegionName := "vadd_13"
  triton {
    r105_z = tl.arange($(rows))
    r105_value = (tl.load($(vmul_31_ptr) + ((((r105_z / $(65536)) % $(2)) * $(65536)) + (((r105_z / $(512)) % $(128)) * $(512)) + (r105_z % $(512))), dtype=tl.float32) + tl.load($(vmul_35_ptr) + ((((r105_z / $(65536)) % $(2)) * $(65536)) + (((r105_z / $(512)) % $(128)) * $(512)) + (r105_z % $(512))), dtype=tl.float32))
    r105_value = r105_value.to(tl.float32)
    r105_value = tl.broadcast_to(r105_value, [$(rows)])
    tl.store($(vadd_13_ptr) + r105_z, r105_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vmul_31") (read1 : 131072 ≤ b "vmul_35") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vadd_13") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 552).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 552).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem add_nan32 (other : FP.Value .fp32) : FP.add .ieeeValue nan32 other = nan32 := by
  unfold FP.add
  cases (FP.prepare .ieeeValue other).decode <;> rfl
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmul_31" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vadd_13" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vadd_13" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change Cell.mk .real ((arithmetic rest).cast (some .fp32) .real .real
    (FP.PermutePair.store32 (FP.add .ieeeValue nan32 ((s.mem "vmul_35" 0).read .real).f32))) = _
  rw [add_nan32]
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmul_31" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 552).take 5) s t ∧ t.mem "vadd_13" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 131072 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage552

namespace Stage557

def code (rows : Nat) : ComputeKernel :=
  let vadd_13_ptr : RegionName := "vadd_13"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  triton {
    r106_z = tl.arange($(rows))
    r106_value = tl.load($(vadd_13_ptr) + ((((r106_z / $(65536)) % $(2)) * $(65536)) + (((r106_z / $(512)) % $(128)) * $(512)) + (r106_z % $(512))), dtype=tl.float32)
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(rows)])
    tl.store($(vto_copy_25_ptr) + r106_z, r106_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vadd_13") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vto_copy_25") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 557).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 557).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vadd_13" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vto_copy_25" 0 = bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_25" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change Cell.mk .bf16 (if (0 : BitVec 64) = minus64 then store16 minus16
    else store16 (FP.cast .bf16 .ieeeValue nan32)) = _
  rw [if_neg (by decide +kernel : (0 : BitVec 64) ≠ minus64)]
  rw [show FP.cast .bf16 .ieeeValue nan32 = FP.Value.qNaN .bf16 by decide +kernel] <;> rfl


attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vadd_13" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 557).take 5) s t ∧ t.mem "vto_copy_25" 0 = bf (FP.Value.qNaN .bf16) := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 131072 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage557

namespace Stage562

private def plan : Plan :=
  ⟨"r107_z", "r107_value",
    (.map .lane (.remainder .lane 576)), 512,
    ⟨"vto_copy_25"⟩, (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 512))) (.map (.sub (.map .lane (.remainder .lane 576)) 0) (.remainder .lane 512))),
    ⟨"vadd_11"⟩, (.add (.add (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 8192)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.quotient .lane 64)) (.remainder .lane 128)) (.times .lane 64))) (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 73728)) (.remainder .lane 2)) (.times .lane 8192)) (.map (.map (.map .lane (.quotient .lane 576)) (.remainder .lane 128)) (.times .lane 64))) (.sub (.map .lane (.remainder .lane 576)) 512)) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "vcat_6" 147456 = (Kernels.original.surfaceBody.drop 562).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((i / 73728) % 2) * 65536) + (((i / 576) % 128) * 512)) + (((i % 576) - 0) % 512)) < WitnessInput.bounds "vto_copy_25"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 65536) + (a2 % 128 * 512)) + a3 % 512) < 131072 := by omega
  exact (fit (i / 73728) (i / 576) ((i % 576) - 0)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change ((((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192) % 2) * 8192) + ((((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64) % 128) * 64)) + ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) % 64)) < WitnessInput.bounds "vadd_11"
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 8192) + (a2 % 128 * 64)) + a3 % 64) < 16384 := by omega
  exact (fit ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 8192) ((((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512)) / 64) (((((i / 73728) % 2) * 8192) + (((i / 576) % 128) * 64)) + ((i % 576) - 512))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 562).take 5) s t := by
  obtain ⟨t, ran, _⟩ := SelectionStage.execute (arithmetic rest) WitnessInput.bounds
    plan "vcat_6" 147456 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute

attribute [local irreducible] Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vto_copy_25" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 562).take 5) s t ∧ t.mem "vcat_6" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (arithmetic rest) WitnessInput.bounds
    plan "vcat_6" 147456 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, (readback ⟨0, by decide⟩).trans ?_⟩
  have chosen : plan.test.offset 0 < plan.threshold := by decide +kernel
  have address : plan.leftIndex.offset 0 = 0 := by decide +kernel
  simp only [Plan.words, Fin.val_mk, if_pos chosen, address]
  rw [show Region.cast plan.leftSource = "vto_copy_25" from rfl, incoming, read_bf]
  rfl

#axiomsClean execute_nan
end Stage562

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense
