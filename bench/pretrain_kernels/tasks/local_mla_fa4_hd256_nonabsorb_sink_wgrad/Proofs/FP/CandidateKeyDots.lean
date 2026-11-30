import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateKeyDots

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (head_mul_zero)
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
  | .later => 454
  | .earlier => 511

def Half.output : Half → RegionName
  | .later => "candidate_vbmm_8"
  | .earlier => "candidate_vbmm_11"

def Half.query : Half → RegionName
  | .later => "candidate_vto_copy_27"
  | .earlier => "candidate_vto_copy_23"

def Half.gradient : Half → RegionName
  | .later => "candidate_vmul_22"
  | .earlier => "candidate_vmul_23"

private def Half.group : Half → RegName
  | .later => "r87_group"
  | .earlier => "r98_group"

private def Half.row : Half → RegName
  | .later => "r87_row"
  | .earlier => "r98_row"

private def Half.col : Half → RegName
  | .later => "r87_col"
  | .earlier => "r98_col"

private def Half.lane : Half → RegName
  | .later => "r87_lane"
  | .earlier => "r98_lane"

private abbrev limits := WitnessInput.bounds

private abbrev Query (s : State Word) (half : Half) :=
  MemoryAs s half.query 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))

private abbrev Zero (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

private def code (rows cols : Nat) (half : Half) : ComputeKernel :=
  let candidate_vto_copy_27 : RegionName := "candidate_vto_copy_27"
  let candidate_vto_copy_23 : RegionName := "candidate_vto_copy_23"
  let candidate_vmul_22 : RegionName := "candidate_vmul_22"
  let candidate_vmul_23 : RegionName := "candidate_vmul_23"
  let candidate_vbmm_8 : RegionName := "candidate_vbmm_8"
  let candidate_vbmm_11 : RegionName := "candidate_vbmm_11"
  match half with
  | .later => triton {
      r87_row = tl.arange($(rows))
      r87_col = tl.arange($(cols))
      r87_lane = tl.arange($(128))
      for r87_group in range($(8)) {
        r87_left = tl.load($(candidate_vto_copy_27) + (((((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) / $(32768)) % $(8)) * $(32768)) + ((((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) / $(256)) % $(128)) * $(256)) + ((((r87_group % $(8)) * $(32768)) + (r87_lane[None, :] * $(256)) + r87_row[:, None]) % $(256))), dtype=tl.float32)
        r87_right = tl.load($(candidate_vmul_22) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) % $(128))), dtype=tl.float32)
        r87_value = tl.dot(r87_left, r87_right)
        r87_value = r87_value.to(tl.float32)
        tl.store($(candidate_vbmm_8) + ((r87_group * $(32768)) + (r87_row[:, None] * $(128)) + r87_col[None, :]), r87_value)
      }
    }
  | .earlier => triton {
      r98_row = tl.arange($(rows))
      r98_col = tl.arange($(cols))
      r98_lane = tl.arange($(128))
      for r98_group in range($(8)) {
        r98_left = tl.load($(candidate_vto_copy_23) + (((((((r98_group % $(8)) * $(32768)) + (r98_lane[None, :] * $(256)) + r98_row[:, None]) / $(32768)) % $(8)) * $(32768)) + ((((((r98_group % $(8)) * $(32768)) + (r98_lane[None, :] * $(256)) + r98_row[:, None]) / $(256)) % $(128)) * $(256)) + ((((r98_group % $(8)) * $(32768)) + (r98_lane[None, :] * $(256)) + r98_row[:, None]) % $(256))), dtype=tl.float32)
        r98_right = tl.load($(candidate_vmul_23) + (((((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(128)) + r98_col[None, :]) / $(16384)) % $(8)) * $(16384)) + ((((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(128)) + r98_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r98_group % $(8)) * $(16384)) + (r98_lane[:, None] * $(128)) + r98_col[None, :]) % $(128))), dtype=tl.float32)
        r98_value = tl.dot(r98_left, r98_right)
        r98_value = r98_value.to(tl.float32)
        tl.store($(candidate_vbmm_11) + ((r98_group * $(32768)) + (r98_row[:, None] * $(128)) + r98_col[None, :]), r98_value)
      }
    }

private theorem source (half : Half) :
    (code 256 128 half).surfaceBody = (Kernels.candidate.surfaceBody.drop half.start).take 4 := by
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
    (g : Nat) (axes : Axes half rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 128)
    (live : g < 8) (left : 262144 ≤ limits half.query) (right : 131072 ≤ limits half.gradient)
    (out : 262144 ≤ limits half.output) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols half)
      (s.setReg half.group .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane, Half.output, Half.query, Half.gradient] at a b c left right out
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
  g * 32768 + index.1.val * 128 + index.2.1.val

private theorem injective_address (m n g : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def queryAddress (g row lane : Nat) : Nat :=
  let i := g % 8 * 32768 + lane * 256 + row
  i / 32768 % 8 * 32768 + i / 256 % 128 * 256 + i % 256

private theorem query_fit (g row lane : Nat) : queryAddress g row lane < 262144 := by
  have fit (group offset column : Nat) :
      group % 8 * 32768 + offset % 128 * 256 + column % 256 < 262144 := by omega
  exact fit _ _ _

private def gradientAddress (g col lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + col
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem gradient_fit (g col lane : Nat) : gradientAddress g col lane < 131072 := by
  have fit (group offset column : Nat) :
      group % 8 * 16384 + offset % 128 * 128 + column % 128 < 131072 := by omega
  exact fit _ _ _

private theorem product_at (half : Half) (s : State Word) (g row col lane : Nat)
    (left : Query s half) (right : Zero s half.gradient 131072) :
    FP.mul .ieeeValue ((s.mem half.query (queryAddress g row lane)).read .real).f32
      ((s.mem half.gradient (gradientAddress g col lane)).read .real).f32 = zero32 := by
  rw [left _ (query_fit g row lane), right _ (gradient_fit g col lane), read_fp]
  exact head_mul_zero Bool.true (decide (queryAddress g row lane % 256 = 0))

private theorem words (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (colsFit : n ≤ 128)
    (left : Query s half) (right : Zero s half.gradient 131072) (i : TileIndex [m, n]) :
    (work rest half m n s g axes).val.mem half.output (address g i) = fp zero32 := by
  cases half <;> simp only [work, Half.output]
  · erw [State.scatter_readback "candidate_vbmm_8" (address g) _ _ i (injective_address m n g colsFit)]
    apply congrArg (Cell.mk .real)
    apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.fp32 rest (show 0 < 128 by decide)
    intro l
    exact product_at .later s g i.1.val i.2.1.val l.val left right
  · erw [State.scatter_readback "candidate_vbmm_11" (address g) _ _ i (injective_address m n g colsFit)]
    apply congrArg (Cell.mk .real)
    apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.fp32 rest (show 0 < 128 by decide)
    intro l
    exact product_at .earlier s g i.1.val i.2.1.val l.val left right

private theorem frame (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ half.output ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest half m n s g axes).val.mem r i = s.mem r i := by
  cases half <;> simp only [work, Half.output] at outside ⊢
  · exact State.scatter_frame "candidate_vbmm_8" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _
  · exact State.scatter_frame "candidate_vbmm_11" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words

private structure Progress (half : Half) (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes half 256 128 s
  values : Zero s half.output (g * 32768)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ half.output → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Query s half) (right : Zero s half.gradient 131072)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress half s g p) :
    ∃ t, Trace (model rest) limits (groupCode 256 128 half) (p.setReg half.group .nat [] (fun _ => g)) t ∧
      Progress half s (g + 1) t := by
  let t := work rest half 256 128 p g known.axes
  have ran : Trace (model rest) limits (groupCode 256 128 half) (p.setReg half.group .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest half 256 128 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by cases half <;> decide +kernel) (by cases half <;> decide +kernel) (by cases half <;> decide +kernel)⟩
  have readLeft : Query p half := fun i valid =>
    (known.frame half.query i (by cases half <;> decide)).trans (left i valid)
  have readRight : Zero p half.gradient 131072 := fun i valid =>
    (known.frame half.gradient i (by cases half <;> decide)).trans (right i valid)
  refine ⟨t.val, ran, keep_axes rest half 256 128 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 32768
    · have disjoint (j : TileIndex [256, 128]) : i ≠ address g j := by unfold address; omega
      exact (frame rest half 256 128 p g known.axes half.output i (Or.inr disjoint)).trans
        (known.values i earlier)
    · let cell : TileIndex [256, 128] :=
        (⟨(i - g * 32768) / 128, by omega⟩, ⟨i % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem half.output) located).symm.trans
        (words rest half 256 128 p g known.axes (Nat.le_refl _) readLeft readRight cell)
  · intro r i outside
    exact (frame rest half 256 128 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (half : Half) (s : State Word) :
    (prepare rest half 256 128 s).val.mem = s.mem := by cases half <;> rfl

attribute [local irreducible] Kernels.candidate prepare work in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Query s half) (right : Zero s half.gradient 131072) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop half.start).take 4) s t ∧
      Zero t half.output 262144 := by
  let a := prepare rest half 256 128 s
  have start : Trace (model rest) limits (axesCode 256 128 half) s a.val :=
    ⟨a.property, prepare_safe rest half 256 128 s⟩
  have ready : Progress half s 0 a.val := by
    refine ⟨axes_ready rest half 256 128 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest half s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (model rest) limits half.group 8 (groupCode 256 128 half)
    (Progress half s) a.val ready (advance rest half s left right)
  exact ⟨t, pin (start.concat loop) ((partition 256 128 half).symm.trans (source half)), out.values⟩

#axiomsClean advance
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateKeyDots
