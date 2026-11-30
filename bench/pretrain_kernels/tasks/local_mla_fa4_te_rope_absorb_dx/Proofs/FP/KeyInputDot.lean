import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.FlatMatrixLoad
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyInputDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model MemoryAs sixteen16 queryWord bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine profile)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev caps := WitnessInput.bounds
private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vcat_12_ptr : RegionName := "candidate_vcat_12"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmm_9_ptr : RegionName := "candidate_vmm_9"
  triton {
    r178_row = tl.arange($(rows))
    r178_col = tl.arange($(cols))
    r178_lane = tl.arange($(576))
    r178_left = tl.load($(candidate_vcat_12_ptr) + ((((((r178_row[:, None] * $(576)) + r178_lane[None, :]) / $(73728)) % $(2)) * $(73728)) + (((((r178_row[:, None] * $(576)) + r178_lane[None, :]) / $(576)) % $(128)) * $(576)) + (((r178_row[:, None] * $(576)) + r178_lane[None, :]) % $(576))), dtype=tl.bfloat16)
    r178_right = tl.load($(candidate_vto_copy_3_ptr) + (((r178_lane[:, None] % $(576)) * $(512)) + (r178_col[None, :] % $(512))), dtype=tl.bfloat16)
    r178_value = tl.dot(r178_left, r178_right)
    r178_value = r178_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_9_ptr) + ((r178_row[:, None] * $(512)) + r178_col[None, :]), r178_value)
  }

private abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
private abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r178_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r178_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [576] "r178_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (model rest) caps (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeOp.eq_def]


private def leftPlan : local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.Layout :=
  ⟨"r178_row", "r178_lane", "r178_left", ⟨"candidate_vcat_12"⟩,
    (.plus (.plus (.times (.remainder (.quotient .lane 73728) 2) 73728) (.times (.remainder (.quotient .lane 576) 128) 576)) (.remainder .lane 576))⟩

private def finishCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 4

private theorem mat_split (rows cols : Nat) :
    matCode rows cols = local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.instruction leftPlan rows 576 :: finishCode rows cols := rfl

private theorem left_address (idx : Nat) : leftPlan.position.evaluate idx < 147456 := by
  change (((((idx / 73728) % 2) * 73728) + (((idx / 576) % 128) * 576)) + (idx % 576)) < 147456
  have fit (a1 a2 a3 : Nat) : (((a1 % 2 * 73728) + (a2 % 128 * 576)) + a3 % 576) < 147456 := by omega
  exact fit ((idx / 73728)) ((idx / 576)) (idx)

private def afterLoad (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r178_left" .bf16 [rows,576] (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 576 s)

private theorem loaded_axes (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    Axes rows cols (afterLoad rows s) := by
  constructor
  · simpa [afterLoad, State.setReg] using axes.rows
  · simpa [afterLoad, State.setReg] using axes.cols
  · simpa [afterLoad, State.setReg] using axes.lanes

private theorem loaded_words (rows : Nat) (s : State Word) :
    (afterLoad rows s).regs .bf16 [rows,576] "r178_left" =
      some (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 576 s) := by
  simp [afterLoad, State.setReg]

private def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,576]) (loaded : s.regs .bf16 [rows,576] "r178_left" = some lhs) :
    {t : State Word // run (model rest) (finishCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded]
  try rfl

private theorem finish_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,576]) (loaded : s.regs .bf16 [rows,576] "r178_left" = some lhs)
    (rh : rows ≤ 256) (ch : cols ≤ 512)
    (right : 294912 ≤ caps "candidate_vto_copy_3")
    (out : 131072 ≤ caps "candidate_vmm_9") :
    Safety.traceSafeList (model rest) caps (finishCode rows cols) s := by
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (matCode rows cols) s = some t} := by
  let later := finish rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
    (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 576 s) (loaded_words rows s)
  refine ⟨later.val, ?_⟩
  rw [mat_split, run, local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read (model rest) leftPlan rows 576 s axes.rows axes.lanes]
  change run (model rest) (finishCode rows cols) (afterLoad rows s) = some later.val
  exact later.property

private theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 256) (ch : cols ≤ 512)
    (left : 147456 ≤ caps "candidate_vcat_12") (right : 294912 ≤ caps "candidate_vto_copy_3")
    (out : 131072 ≤ caps "candidate_vmm_9") :
    Safety.traceSafeList (model rest) caps (matCode rows cols) s := by
  rw [mat_split]
  apply Safety.traceSafeList_cons_of_step (t := afterLoad rows s)
  · exact local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.safe (model rest) leftPlan rows 576 s caps axes.rows axes.lanes
      (fun i => (left_address i).trans_le left)
  · exact local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read (model rest) leftPlan rows 576 s axes.rows axes.lanes
  · exact finish_safe rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
      (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 576 s) (loaded_words rows s) rh ch right out

private theorem source :
    (code 256 512).surfaceBody = (Kernels.candidate.surfaceBody.drop 902).take 8 := rfl

private def address {rows cols : Nat} (i : TileIndex [rows, cols]) : Nat :=
  i.1.val * 512 + i.2.1.val

private theorem injective (rows cols : Nat) (fit : cols ≤ 512) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def rightOffset (x y : Nat) : Nat := (((x % (576)) * (512)) + (y % (512)))

private theorem right_fits (x y : Nat) : rightOffset x y < 294912 := by
  unfold rightOffset
  omega

private abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_3" 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

private theorem zero_product (i : Nat) (sign : Bool) :
    IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign))
      (FP.cast .fp32 .ieeeValue (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))) := by
  split <;> cases sign <;> first
  | exact ⟨Bool.false, by decide +kernel⟩
  | exact ⟨Bool.true, by decide +kernel⟩

private theorem word (rest : Algebra Word) (s : State Word) (i : TileIndex [256, 512])
    (axes : Axes 256 512 s) (left : ZeroMemory s "candidate_vcat_12" 147456) (right : Coefficients s) :
    (evaluate (profile rest) 256 512 s axes).val.mem "candidate_vmm_9" (address i) = bf plus16 := by
  simp only [evaluate, finish]
  erw [State.scatter_readback "candidate_vmm_9" (@address 256 512) _ _ i (injective 256 512 (by decide))]
  apply GradientZeroWords.bf16_dot (profile rest)
  intro lane
  rw [local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read_cell]
  let leftOff := leftPlan.position.evaluate (i.1.val * 576 + lane.val)
  let rightOff := rightOffset lane.val i.2.1.val
  obtain ⟨sign, leftWord⟩ := left leftOff (left_address _)
  have rightWord := right rightOff (right_fits _ _)
  change IsZero (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_12" leftOff).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_3" rightOff).read .bf16).bf))
  rw [leftWord, rightWord]
  simp only [read_bf]
  exact zero_product rightOff sign

attribute [local irreducible] evaluate prepare Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_12" 147456) (right : Coefficients s) :
    ∃ t, Trace (machine rest) caps ((Kernels.candidate.surfaceBody.drop 902).take 8) s t ∧
      MemoryAs t "candidate_vmm_9" 131072 (fun _ => bf plus16) := by
  let a := prepare (profile rest) 256 512 s
  let axes := prepared (profile rest) 256 512 s
  let t := evaluate (profile rest) 256 512 a.val axes
  have addresses : Trace (machine rest) caps (axesCode 256 512) s a.val :=
    ⟨a.property, prepare_safe (profile rest) 256 512 s⟩
  have dot : Trace (machine rest) caps (matCode 256 512) a.val t.val :=
    ⟨t.property, safe (profile rest) 256 512 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have checked : Trace (machine rest) caps (code 256 512).surfaceBody s t.val :=
    List.take_append_drop 3 (code 256 512).surfaceBody ▸ addresses.concat dot
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have before : ZeroMemory a.val "candidate_vcat_12" 147456 := by rw [ZeroMemory, same]; exact left
  have weights : Coefficients a.val := by rw [Coefficients, MemoryAs, same]; exact right
  refine ⟨t.val, pin checked source, ?_⟩
  intro i live
  let pos : TileIndex [256, 512] :=
    (⟨i / 512, by omega⟩, ⟨i % 512, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have loc : address pos = i := by simp only [address, pos, Fin.val_mk]; omega
  exact loc ▸ word rest a.val pos axes before weights

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyInputDot
