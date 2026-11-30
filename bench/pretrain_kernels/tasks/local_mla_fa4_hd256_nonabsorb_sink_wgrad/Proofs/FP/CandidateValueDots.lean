import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateValueDots

open VeriTile Triton FP.Structural
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word product)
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
  | .later => 416
  | .earlier => 473

def Half.output : Half → RegionName
  | .later => "candidate_vbmm_6"
  | .earlier => "candidate_vbmm_9"

def Half.weights : Half → RegionName
  | .later => "candidate_vto_copy_30"
  | .earlier => "candidate_vto_copy_26"

private def Half.group : Half → RegName
  | .later => "r80_group"
  | .earlier => "r91_group"

private def Half.row : Half → RegName
  | .later => "r80_row"
  | .earlier => "r91_row"

private def Half.col : Half → RegName
  | .later => "r80_col"
  | .earlier => "r91_col"

private def Half.lane : Half → RegName
  | .later => "r80_lane"
  | .earlier => "r91_lane"

private def Half.base : Half → Nat
  | .later => 262144
  | .earlier => 0

private abbrev limits := WitnessInput.bounds
private abbrev Weights (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun i => bf (word i))

private def code (rows cols : Nat) (half : Half) : ComputeKernel :=
  let candidate_vmm_4 : RegionName := "candidate_vmm_4"
  let candidate_vto_copy_30 : RegionName := "candidate_vto_copy_30"
  let candidate_vto_copy_26 : RegionName := "candidate_vto_copy_26"
  let candidate_vbmm_6 : RegionName := "candidate_vbmm_6"
  let candidate_vbmm_9 : RegionName := "candidate_vbmm_9"
  match half with
  | .later => triton {
      r80_row = tl.arange($(rows))
      r80_col = tl.arange($(cols))
      r80_lane = tl.arange($(128))
      for r80_group in range($(8)) {
        r80_left = tl.load($(candidate_vto_copy_30) + (((((((r80_group % $(8)) * $(16384)) + (r80_lane[None, :] * $(128)) + r80_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r80_group % $(8)) * $(16384)) + (r80_lane[None, :] * $(128)) + r80_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r80_group % $(8)) * $(16384)) + (r80_lane[None, :] * $(128)) + r80_row[:, None]) % $(128))), dtype=tl.bfloat16)
        r80_right = tl.load($(candidate_vmm_4) + (((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r80_group % $(8)) * $(32768)) + (r80_lane[:, None] * $(256)) + r80_col[None, :]) % $(256)) + $(262144)), dtype=tl.bfloat16)
        r80_value = tl.dot(r80_left, r80_right)
        r80_value = r80_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_6) + ((r80_group * $(32768)) + (r80_row[:, None] * $(256)) + r80_col[None, :]), r80_value)
      }
    }
  | .earlier => triton {
      r91_row = tl.arange($(rows))
      r91_col = tl.arange($(cols))
      r91_lane = tl.arange($(128))
      for r91_group in range($(8)) {
        r91_left = tl.load($(candidate_vto_copy_26) + (((((((r91_group % $(8)) * $(16384)) + (r91_lane[None, :] * $(128)) + r91_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r91_group % $(8)) * $(16384)) + (r91_lane[None, :] * $(128)) + r91_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r91_group % $(8)) * $(16384)) + (r91_lane[None, :] * $(128)) + r91_row[:, None]) % $(128))), dtype=tl.bfloat16)
        r91_right = tl.load($(candidate_vmm_4) + (((((((r91_group % $(8)) * $(32768)) + (r91_lane[:, None] * $(256)) + r91_col[None, :]) / $(256)) % $(128)) * $(2048)) + ((((((r91_group % $(8)) * $(32768)) + (r91_lane[:, None] * $(256)) + r91_col[None, :]) / $(32768)) % $(8)) * $(256)) + ((((r91_group % $(8)) * $(32768)) + (r91_lane[:, None] * $(256)) + r91_col[None, :]) % $(256))), dtype=tl.bfloat16)
        r91_value = tl.dot(r91_left, r91_right)
        r91_value = r91_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_9) + ((r91_group * $(32768)) + (r91_row[:, None] * $(256)) + r91_col[None, :]), r91_value)
      }
    }

private theorem source (half : Half) :
    (code 128 256 half).surfaceBody = (Kernels.candidate.surfaceBody.drop half.start).take 4 := by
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
  lane : s.regs .nat [128] half.lane = some (fun i => i.1.val)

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
    (g : Nat) (axes : Axes half rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 256)
    (live : g < 8) (left : 131072 ≤ limits half.weights) (right : 524288 ≤ limits "candidate_vmm_4")
    (out : 262144 ≤ limits half.output) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols half)
      (s.setReg half.group .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane, Half.output, Half.weights] at a b c left out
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
  g * 32768 + index.1.val * 256 + index.2.1.val

private theorem injective_address (m n g : Nat) (colsFit : n ≤ 256) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def weightAddress (g row lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + row
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem weight_fit (g row lane : Nat) : weightAddress g row lane < 131072 := by
  have fit (group offset column : Nat) :
      group % 8 * 16384 + offset % 128 * 128 + column % 128 < 131072 := by omega
  exact fit _ _ _

private def gradientAddress (base g col lane : Nat) : Nat :=
  let i := g % 8 * 32768 + lane * 256 + col
  i / 256 % 128 * 2048 + i / 32768 % 8 * 256 + i % 256 + base

private theorem gradient_fit (half : Half) (g col lane : Nat) :
    gradientAddress half.base g col lane < 524288 := by
  cases half <;> simp only [gradientAddress, Half.base] <;> omega

private abbrev zeroMemory (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private theorem product_at (half : Half) (s : State Word) (g row col lane : Nat)
    (left : Weights s half.weights) (right : zeroMemory s "candidate_vmm_4" 524288) :
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem half.weights
        (weightAddress g row lane)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vmm_4"
        (gradientAddress half.base g col lane)).read .bf16).bf) = zero32 := by
  rw [left _ (weight_fit g row lane), right _ (gradient_fit half g col lane), read_bf]
  exact product (weightAddress g row lane)

private theorem words (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (colsFit : n ≤ 256)
    (left : Weights s half.weights) (right : zeroMemory s "candidate_vmm_4" 524288)
    (i : TileIndex [m, n]) :
    (work rest half m n s g axes).val.mem half.output (address g i) = bf plus16 := by
  cases half <;> simp only [work, Half.output]
  · erw [State.scatter_readback "candidate_vbmm_6" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    exact product_at .later s g i.1.val i.2.1.val l.val left right
  · erw [State.scatter_readback "candidate_vbmm_9" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    exact product_at .earlier s g i.1.val i.2.1.val l.val left right

private theorem frame (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ half.output ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest half m n s g axes).val.mem r i = s.mem r i := by
  cases half <;> simp only [work, Half.output] at outside ⊢
  · exact State.scatter_frame "candidate_vbmm_6" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _
  · exact State.scatter_frame "candidate_vbmm_9" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words

private structure Progress (half : Half) (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes half 128 256 s
  values : zeroMemory s half.output (g * 32768)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ half.output → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Weights s half.weights) (right : zeroMemory s "candidate_vmm_4" 524288)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress half s g p) :
    ∃ t, Trace (model rest) limits (groupCode 128 256 half) (p.setReg half.group .nat [] (fun _ => g)) t ∧
      Progress half s (g + 1) t := by
  let t := work rest half 128 256 p g known.axes
  have ran : Trace (model rest) limits (groupCode 128 256 half) (p.setReg half.group .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest half 128 256 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by cases half <;> decide +kernel) (by decide +kernel) (by cases half <;> decide +kernel)⟩
  have readLeft : Weights p half.weights := fun i valid =>
    (known.frame half.weights i (by cases half <;> decide)).trans (left i valid)
  have readRight : zeroMemory p "candidate_vmm_4" 524288 := fun i valid =>
    (known.frame "candidate_vmm_4" i (by cases half <;> decide)).trans (right i valid)
  refine ⟨t.val, ran, keep_axes rest half 128 256 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 32768
    · have disjoint (j : TileIndex [128, 256]) : i ≠ address g j := by unfold address; omega
      exact (frame rest half 128 256 p g known.axes half.output i (Or.inr disjoint)).trans
        (known.values i earlier)
    · let cell : TileIndex [128, 256] :=
        (⟨(i - g * 32768) / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem half.output) located).symm.trans
        (words rest half 128 256 p g known.axes (Nat.le_refl _) readLeft readRight cell)
  · intro r i outside
    exact (frame rest half 128 256 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (half : Half) (s : State Word) :
    (prepare rest half 128 256 s).val.mem = s.mem := by cases half <;> rfl

attribute [local irreducible] Kernels.candidate prepare work in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Weights s half.weights) (right : zeroMemory s "candidate_vmm_4" 524288) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop half.start).take 4) s t ∧
      zeroMemory t half.output 262144 := by
  let a := prepare rest half 128 256 s
  have start : Trace (model rest) limits (axesCode 128 256 half) s a.val :=
    ⟨a.property, prepare_safe rest half 128 256 s⟩
  have ready : Progress half s 0 a.val := by
    refine ⟨axes_ready rest half 128 256 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest half s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (model rest) limits half.group 8 (groupCode 128 256 half)
    (Progress half s) a.val ready (advance rest half s left right)
  exact ⟨t, pin (start.concat loop) ((partition 128 256 half).symm.trans (source half)), out.values⟩

#axiomsClean advance
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateValueDots
