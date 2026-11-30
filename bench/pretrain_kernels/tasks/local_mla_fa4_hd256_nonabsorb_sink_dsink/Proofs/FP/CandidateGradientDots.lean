import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientDots

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

inductive Half where
  | later | earlier

def Half.start : Half → Nat
  | .later => 406
  | .earlier => 441

def Half.output : Half → RegionName
  | .later => "candidate_vbmm_6"
  | .earlier => "candidate_vbmm_7"

private def Half.group : Half → RegName
  | .later => "r78_group"
  | .earlier => "r84_group"

private def Half.row : Half → RegName
  | .later => "r78_row"
  | .earlier => "r84_row"

private def Half.col : Half → RegName
  | .later => "r78_col"
  | .earlier => "r84_col"

private def Half.lane : Half → RegName
  | .later => "r78_lane"
  | .earlier => "r84_lane"

private def Half.base : Half → Nat
  | .later => 262144
  | .earlier => 0

private abbrev limits := WitnessInput.bounds

private def code (rows cols : Nat) (half : Half) : ComputeKernel :=
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  match half with
  | .later => triton {
      r78_row = tl.arange($(rows))
      r78_col = tl.arange($(cols))
      r78_lane = tl.arange($(256))
      for r78_group in range($(8)) {
        r78_left = tl.load($(candidate_vmm_4_ptr) + (((((((r78_group % $(8)) * $(32768)) + (r78_row[:, None] * $(256)) + r78_lane[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r78_group % $(8)) * $(32768)) + (r78_row[:, None] * $(256)) + r78_lane[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r78_group % $(8)) * $(32768)) + (r78_row[:, None] * $(256)) + r78_lane[None, :]) % $(256)) + $(262144)), dtype=tl.bfloat16)
        r78_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r78_group % $(8)) * $(32768)) + (r78_col[None, :] * $(256)) + r78_lane[:, None]) / $(256)) % $(128)) * $(2048)) + ((((((r78_group % $(8)) * $(32768)) + (r78_col[None, :] * $(256)) + r78_lane[:, None]) / $(32768)) % $(8)) * $(256)) + ((((r78_group % $(8)) * $(32768)) + (r78_col[None, :] * $(256)) + r78_lane[:, None]) % $(256)) + $(262144)), dtype=tl.bfloat16)
        r78_value = tl.dot(r78_left, r78_right)
        r78_value = r78_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_6_ptr) + ((r78_group * $(16384)) + (r78_row[:, None] * $(128)) + r78_col[None, :]), r78_value)
      }
    }
  | .earlier => triton {
      r84_row = tl.arange($(rows))
      r84_col = tl.arange($(cols))
      r84_lane = tl.arange($(256))
      for r84_group in range($(8)) {
        r84_left = tl.load($(candidate_vmm_4_ptr) + (((((((r84_group % $(8)) * $(32768)) + (r84_row[:, None] * $(256)) + r84_lane[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r84_group % $(8)) * $(32768)) + (r84_row[:, None] * $(256)) + r84_lane[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r84_group % $(8)) * $(32768)) + (r84_row[:, None] * $(256)) + r84_lane[None, :]) % $(256))), dtype=tl.bfloat16)
        r84_right = tl.load($(candidate_vbmm_1_ptr) + (((((((r84_group % $(8)) * $(32768)) + (r84_col[None, :] * $(256)) + r84_lane[:, None]) / $(256)) % $(128)) * $(2048)) + ((((((r84_group % $(8)) * $(32768)) + (r84_col[None, :] * $(256)) + r84_lane[:, None]) / $(32768)) % $(8)) * $(256)) + ((((r84_group % $(8)) * $(32768)) + (r84_col[None, :] * $(256)) + r84_lane[:, None]) % $(256))), dtype=tl.bfloat16)
        r84_value = tl.dot(r84_left, r84_right)
        r84_value = r84_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_7_ptr) + ((r84_group * $(16384)) + (r84_row[:, None] * $(128)) + r84_col[None, :]), r84_value)
      }
    }

private theorem source (half : Half) :
    (code 128 128 half).surfaceBody = (Kernels.candidate.surfaceBody.drop half.start).take 4 := by
  cases half <;> rfl

private abbrev axesCode (rows cols : Nat) (half : Half) := (code rows cols half).surfaceBody.take 3

private def groupCode (rows cols : Nat) (half : Half) : List ComputeStmt :=
  match ((code rows cols half).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (rows cols : Nat) (half : Half) :
    (code rows cols half).surfaceBody = axesCode rows cols half ++
      [.forRangeDyn half.group (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols half)] := by
  cases half <;> rfl

private structure Axes (half : Half) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] half.row = some (fun i => i.1.val)
  col : s.regs .nat [cols] half.col = some (fun i => i.1.val)
  lane : s.regs .nat [256] half.lane = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols half) s = some t} := by
  cases half <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
       evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim]
     try rfl)

private theorem axes_ready (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    Axes half rows cols (prepare rest half rows cols s).val := by
  cases half <;> constructor <;> simp [prepare, Half.row, Half.col, Half.lane, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (model rest) limits (axesCode rows cols half) s := by
  cases half <;>
    simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, Safety.traceSafeList,
      Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols half)
      (s.setReg half.group .nat [] (fun _ => g)) = some t} := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane] at a b c
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Half.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, a, b, c]
    try rfl

private theorem work_safe (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (live : g < 8) (left : 524288 ≤ limits "candidate_vmm_4") (right : 524288 ≤ limits "candidate_vbmm_1")
    (out : 131072 ≤ limits half.output) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols half)
      (s.setReg half.group .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane, Half.output] at a b c out
  all_goals
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Half.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, a, b, c]
    repeat' constructor
    all_goals
      try intro i
      try intro j
      try have hi := i.isLt
      try have hj := j.isLt
      first
      | refine Nat.lt_of_lt_of_le ?_ out
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ left
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ right
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem keep_axes (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) : Axes half rows cols (work rest half rows cols s g axes).val := by
  cases half <;> constructor <;>
    simp [work, Half.row, Half.col, Half.lane, State.setReg, State.scatter_regs] <;>
    first | exact axes.row | exact axes.col | exact axes.lane

private def address {m n : Nat} (g : Nat) (index : TileIndex [m, n]) :=
  g * 16384 + index.1.val * 128 + index.2.1.val

private theorem injective_address (m n g : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def operand (base g row lane : Nat) : Nat :=
  let x := g % 8 * 32768 + row * 256 + lane
  x / 256 % 128 * 2048 + x / 32768 % 8 * 256 + x % 256 + base

private theorem operand_lt (half : Half) (g row lane : Nat) : operand half.base g row lane < 524288 := by
  cases half <;> simp only [operand, Half.base] <;> omega

private abbrev zeroMemory (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private theorem words (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (colsFit : n ≤ 128)
    (left : zeroMemory s "candidate_vmm_4" 524288) (right : zeroMemory s "candidate_vbmm_1" 524288)
    (i : TileIndex [m, n]) : (work rest half m n s g axes).val.mem half.output (address g i) = bf plus16 := by
  cases half <;> simp only [work, Half.output]
  · erw [State.scatter_readback "candidate_vbmm_6" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    change FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vmm_4"
        (operand 262144 g i.1.val l.val)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vbmm_1"
        (operand 262144 g i.2.1.val l.val)).read .bf16).bf) = zero32
    rw [left (operand 262144 g i.1.val l.val) (operand_lt .later g i.1.val l.val),
      right (operand 262144 g i.2.1.val l.val) (operand_lt .later g i.2.1.val l.val), read_bf]
    decide +kernel
  · erw [State.scatter_readback "candidate_vbmm_7" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    change FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vmm_4"
        (operand 0 g i.1.val l.val)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vbmm_1"
        (operand 0 g i.2.1.val l.val)).read .bf16).bf) = zero32
    rw [left (operand 0 g i.1.val l.val) (operand_lt .earlier g i.1.val l.val),
      right (operand 0 g i.2.1.val l.val) (operand_lt .earlier g i.2.1.val l.val), read_bf]
    decide +kernel

private theorem frame (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ half.output ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest half m n s g axes).val.mem r i = s.mem r i := by
  cases half <;> simp only [work, Half.output] at outside ⊢
  · exact State.scatter_frame "candidate_vbmm_6" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _
  · exact State.scatter_frame "candidate_vbmm_7" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words

private structure Progress (half : Half) (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes half 128 128 s
  values : zeroMemory s half.output (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ half.output → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (half : Half) (s : State Word)
    (left : zeroMemory s "candidate_vmm_4" 524288) (right : zeroMemory s "candidate_vbmm_1" 524288)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress half s g p) :
    ∃ t, Trace (model rest) limits (groupCode 128 128 half) (p.setReg half.group .nat [] (fun _ => g)) t ∧
      Progress half s (g + 1) t := by
  let t := work rest half 128 128 p g known.axes
  have ran : Trace (model rest) limits (groupCode 128 128 half) (p.setReg half.group .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest half 128 128 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by decide +kernel) (by decide +kernel) (by cases half <;> decide +kernel)⟩
  have readLeft : zeroMemory p "candidate_vmm_4" 524288 := fun i valid =>
    (known.frame "candidate_vmm_4" i (by cases half <;> decide)).trans (left i valid)
  have readRight : zeroMemory p "candidate_vbmm_1" 524288 := fun i valid =>
    (known.frame "candidate_vbmm_1" i (by cases half <;> decide)).trans (right i valid)
  refine ⟨t.val, ran, keep_axes rest half 128 128 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 16384
    · have disjoint (j : TileIndex [128, 128]) : i ≠ address g j := by unfold address; omega
      exact (frame rest half 128 128 p g known.axes half.output i (Or.inr disjoint)).trans
        (known.values i earlier)
    · let cell : TileIndex [128, 128] :=
        (⟨(i - g * 16384) / 128, by omega⟩, ⟨i % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem half.output) located).symm.trans
        (words rest half 128 128 p g known.axes (Nat.le_refl _) readLeft readRight cell)
  · intro r i outside
    exact (frame rest half 128 128 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (half : Half) (s : State Word) :
    (prepare rest half 128 128 s).val.mem = s.mem := by cases half <;> rfl

attribute [local irreducible] Kernels.candidate prepare work in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : zeroMemory s "candidate_vmm_4" 524288) (right : zeroMemory s "candidate_vbmm_1" 524288) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop half.start).take 4) s t ∧
      zeroMemory t half.output 131072 := by
  let a := prepare rest half 128 128 s
  have start : Trace (model rest) limits (axesCode 128 128 half) s a.val :=
    ⟨a.property, prepare_safe rest half 128 128 s⟩
  have ready : Progress half s 0 a.val := by
    refine ⟨axes_ready rest half 128 128 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest half s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (model rest) limits half.group 8 (groupCode 128 128 half)
    (Progress half s) a.val ready (advance rest half s left right)
  exact ⟨t, pin (start.concat loop) ((partition 128 128 half).symm.trans (source half)), out.values⟩

#axiomsClean advance
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientDots
