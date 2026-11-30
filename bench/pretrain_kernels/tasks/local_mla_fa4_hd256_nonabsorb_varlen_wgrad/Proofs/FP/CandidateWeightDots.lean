import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateWeightDots

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (one16)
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

inductive Portion where
  | value | key

def Portion.start : Portion → Nat
  | .value => 678
  | .key => 682

def Portion.output : Portion → RegionName
  | .value => "candidate_vbmm_17"
  | .key => "candidate_vbmm_18"

def Portion.gradient : Portion → RegionName
  | .value => "candidate_vadd_11"
  | .key => "candidate_vadd_12"

def Portion.columns : Portion → Nat
  | .value => 2048
  | .key => 1536

def Portion.inputCells : Portion → Nat
  | .value => 262144
  | .key => 262144

private def Portion.group : Portion → RegName
  | .value => "r131_group"
  | .key => "r132_group"

private def Portion.row : Portion → RegName
  | .value => "r131_row"
  | .key => "r132_row"

private def Portion.col : Portion → RegName
  | .value => "r131_col"
  | .key => "r132_col"

private def Portion.lane : Portion → RegName
  | .value => "r131_lane"
  | .key => "r132_lane"

private abbrev limits := WitnessInput.bounds

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => bf one16)

private abbrev Zero (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private def code (rows cols : Nat) (portion : Portion) : ComputeKernel :=
  let candidate_vto_copy_22 : RegionName := "candidate_vto_copy_22"
  let candidate_vadd_11 : RegionName := "candidate_vadd_11"
  let candidate_vadd_12 : RegionName := "candidate_vadd_12"
  let candidate_vbmm_17 : RegionName := "candidate_vbmm_17"
  let candidate_vbmm_18 : RegionName := "candidate_vbmm_18"
  match portion with
  | .value => triton {
      r131_row = tl.arange($(rows))
      r131_col = tl.arange($(cols))
      r131_lane = tl.arange($(128))
      for r131_group in range($(1)) {
        r131_left = tl.load($(candidate_vto_copy_22) + ((((((r131_lane[None, :] * $(256)) + r131_row[:, None]) / $(256)) % $(128)) * $(256)) + (((r131_lane[None, :] * $(256)) + r131_row[:, None]) % $(256))), dtype=tl.bfloat16)
        r131_right = tl.load($(candidate_vadd_11) + ((((((r131_lane[:, None] * $(2048)) + r131_col[None, :]) / $(2048)) % $(128)) * $(2048)) + (((((r131_lane[:, None] * $(2048)) + r131_col[None, :]) / $(256)) % $(8)) * $(256)) + (((r131_lane[:, None] * $(2048)) + r131_col[None, :]) % $(256))), dtype=tl.bfloat16)
        r131_value = tl.dot(r131_left, r131_right)
        r131_value = r131_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_17) + ((r131_group * $(524288)) + (r131_row[:, None] * $(2048)) + r131_col[None, :]), r131_value)
      }
    }
  | .key => triton {
      r132_row = tl.arange($(rows))
      r132_col = tl.arange($(cols))
      r132_lane = tl.arange($(128))
      for r132_group in range($(1)) {
        r132_left = tl.load($(candidate_vto_copy_22) + ((((((r132_lane[None, :] * $(256)) + r132_row[:, None]) / $(256)) % $(128)) * $(256)) + (((r132_lane[None, :] * $(256)) + r132_row[:, None]) % $(256))), dtype=tl.bfloat16)
        r132_right = tl.load($(candidate_vadd_12) + ((((((r132_lane[:, None] * $(1536)) + r132_col[None, :]) / $(1536)) % $(128)) * $(2048)) + (((((r132_lane[:, None] * $(1536)) + r132_col[None, :]) / $(192)) % $(8)) * $(256)) + (((r132_lane[:, None] * $(1536)) + r132_col[None, :]) % $(192))), dtype=tl.bfloat16)
        r132_value = tl.dot(r132_left, r132_right)
        r132_value = r132_value.to(tl.bfloat16)
        tl.store($(candidate_vbmm_18) + ((r132_group * $(393216)) + (r132_row[:, None] * $(1536)) + r132_col[None, :]), r132_value)
      }
    }

private theorem source (portion : Portion) :
    (code 256 portion.columns portion).surfaceBody = (Kernels.candidate.surfaceBody.drop portion.start).take 4 := by
  cases portion <;> rfl

private abbrev axesCode (rows cols : Nat) (portion : Portion) := (code rows cols portion).surfaceBody.take 3

private def groupCode (rows cols : Nat) (portion : Portion) : List ComputeStmt :=
  match ((code rows cols portion).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (rows cols : Nat) (portion : Portion) :
    (code rows cols portion).surfaceBody = axesCode rows cols portion ++
      [.forRangeDyn portion.group (.constNat 0) (.constNat 1) (.constNat 1) (groupCode rows cols portion)] := by
  cases portion <;> rfl

private structure Axes (portion : Portion) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] portion.row = some (fun i => i.1.val)
  col : s.regs .nat [cols] portion.col = some (fun i => i.1.val)
  lane : s.regs .nat [128] portion.lane = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (portion : Portion) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols portion) s = some t} := by
  cases portion <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
       evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim]
     try rfl)

private theorem axes_ready (rest : Algebra Word) (portion : Portion) (rows cols : Nat) (s : State Word) :
    Axes portion rows cols (prepare rest portion rows cols s).val := by
  cases portion <;> constructor <;> simp [prepare, Portion.row, Portion.col, Portion.lane, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (portion : Portion) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (model rest) limits (axesCode rows cols portion) s := by
  cases portion <;>
    simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, Safety.traceSafeList,
      Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (portion : Portion) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes portion rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols portion)
      (s.setReg portion.group .nat [] (fun _ => g)) = some t} := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases portion <;> simp only [Portion.row, Portion.col, Portion.lane] at a b c
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Portion.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, a, b, c]
    try rfl

private theorem work_safe (rest : Algebra Word) (portion : Portion) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes portion rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ portion.columns)
    (live : g < 1) (left : 32768 ≤ limits "candidate_vto_copy_22") (right : portion.inputCells ≤ limits portion.gradient)
    (out : 256 * portion.columns ≤ limits portion.output) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols portion)
      (s.setReg portion.group .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases portion <;> simp only [Portion.row, Portion.col, Portion.lane, Portion.output, Portion.columns, Portion.gradient, Portion.inputCells] at a b c colsFit right out
  all_goals
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Portion.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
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

private def address {m n : Nat} (portion : Portion) (index : TileIndex [m, n]) :=
  index.1.val * portion.columns + index.2.1.val

private theorem injective_address (m n : Nat) (portion : Portion) (colsFit : n ≤ portion.columns) :
    Function.Injective (@address m n portion) := by
  cases portion
  all_goals
    intro x y same
    have hx := x.2.1.isLt
    have hy := y.2.1.isLt
    simp only [address, Portion.columns] at same colsFit
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def coefficientAddress (row lane : Nat) : Nat :=
  let i := lane * 256 + row
  i / 256 % 128 * 256 + row % 256

private theorem coefficient_fit (row lane : Nat) : coefficientAddress row lane < 32768 := by
  dsimp only [coefficientAddress]
  omega

private def gradientAddress (portion : Portion) (lane col : Nat) : Nat :=
  let i := lane * portion.columns + col
  match portion with
  | .value => i / 2048 % 128 * 2048 + i / 256 % 8 * 256 + i % 256
  | .key => i / 1536 % 128 * 2048 + i / 192 % 8 * 256 + i % 192

private theorem gradient_fit (portion : Portion) (lane col : Nat) :
    gradientAddress portion lane col < portion.inputCells := by
  cases portion <;> simp only [gradientAddress, Portion.columns, Portion.inputCells] <;> omega

private theorem one_times_zero :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) (FP.cast .fp32 .ieeeValue plus16) = zero32 :=
  by decide +kernel

private theorem words (rest : Algebra Word) (portion : Portion) (m n : Nat) (s : State Word)
    (axes : Axes portion m n s) (colsFit : n ≤ portion.columns)
    (left : Coefficients s) (right : Zero s portion.gradient portion.inputCells)
    (i : TileIndex [m, n]) :
    (work rest portion m n s 0 axes).val.mem portion.output (address portion i) = bf plus16 := by
  cases portion <;> simp only [work, Portion.output, address, Portion.columns, Nat.zero_mul, Nat.zero_add]
  · rw [State.scatter_readback "candidate_vbmm_17" (fun j : TileIndex [m, n] => j.1.val * 2048 + j.2.1.val)
      _ _ i (injective_address m n .value colsFit)]
    apply zero_result rest
    intro l
    have lhs := left _ (coefficient_fit i.1.val l.val)
    have rhs := right _ (gradient_fit .value l.val i.2.1.val)
    dsimp only [coefficientAddress, gradientAddress, Portion.columns, Portion.gradient] at lhs rhs
    dsimp only
    rw [lhs, rhs, read_bf, read_bf]
    exact one_times_zero
  · rw [State.scatter_readback "candidate_vbmm_18" (fun j : TileIndex [m, n] => j.1.val * 1536 + j.2.1.val)
      _ _ i (injective_address m n .key colsFit)]
    apply zero_result rest
    intro l
    have lhs := left _ (coefficient_fit i.1.val l.val)
    have rhs := right _ (gradient_fit .key l.val i.2.1.val)
    dsimp only [coefficientAddress, gradientAddress, Portion.columns, Portion.gradient] at lhs rhs
    dsimp only
    rw [lhs, rhs, read_bf, read_bf]
    exact one_times_zero

private theorem all_cells (rest : Algebra Word) (portion : Portion) (s : State Word)
    (axes : Axes portion 256 portion.columns s)
    (coeff : Coefficients s) (gradient : Zero s portion.gradient portion.inputCells) :
    Zero (work rest portion 256 portion.columns s 0 axes).val portion.output (256 * portion.columns) := by
  intro i live
  let j := FP.DenseTile.matrixIndex 256 portion.columns i live
  have located : address portion j = i := by
    simpa only [address, j, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero, Nat.zero_add]
      using FP.DenseTile.matrixIndex_offset 256 portion.columns i live
  rw [← located]
  exact words rest portion 256 portion.columns s axes (Nat.le_refl _) coeff gradient j

private def Progress (portion : Portion) (g : Nat) (s : State Word) : Prop :=
  if g = 0 then Axes portion 256 portion.columns s ∧ Coefficients s ∧ Zero s portion.gradient portion.inputCells
  else Zero s portion.output (256 * portion.columns)

attribute [local irreducible] prepare work Kernels.candidate in
theorem execute (rest : Algebra Word) (portion : Portion) (s : State Word)
    (coeff : Coefficients s) (gradient : Zero s portion.gradient portion.inputCells) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop portion.start).take 4) s t ∧
      Zero t portion.output (256 * portion.columns) := by
  let cols := portion.columns
  let a := prepare rest portion 256 cols s
  have initial : Trace (model rest) limits (axesCode 256 cols portion) s a.val :=
    ⟨a.property, prepare_safe rest portion 256 cols s⟩
  have mem : a.val.mem = s.mem := by unfold a cols prepare; cases portion <;> rfl
  have start : Progress portion 0 a.val := by
    simp only [Progress, if_pos rfl]
    exact ⟨axes_ready rest portion 256 cols s,
      fun i live => (congrFun (congrFun mem _) i).trans (coeff i live),
      fun i live => (congrFun (congrFun mem _) i).trans (gradient i live)⟩
  have advance (g : Nat) (p : State Word) (live : g < 1) (before : Progress portion g p) :
      ∃ t, Trace (model rest) limits (groupCode 256 cols portion)
        (p.setReg portion.group .nat [] (fun _ => g)) t ∧ Progress portion (g + 1) t := by
    have atZero : g = 0 := by omega
    subst g
    simp only [Progress, if_pos rfl] at before
    obtain ⟨axes, lhs, rhs⟩ := before
    let t := work rest portion 256 cols p 0 axes
    have ran : Trace (model rest) limits (groupCode 256 cols portion)
        (p.setReg portion.group .nat [] (fun _ => 0)) t.val :=
      ⟨t.property, work_safe rest portion 256 cols p 0 axes (Nat.le_refl _) (Nat.le_refl _) (by decide)
        (by decide +kernel) (by cases portion <;> decide +kernel) (by cases portion <;> decide +kernel)⟩
    exact ⟨t.val, ran, all_cells rest portion p axes lhs rhs⟩
  obtain ⟨t, tail, result⟩ := indexed_loop (model rest) limits portion.group 1 (groupCode 256 cols portion)
    (Progress portion) a.val start advance
  exact ⟨t, pin (initial.concat tail) ((partition 256 cols portion).symm.trans (source portion)), result⟩

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateWeightDots
