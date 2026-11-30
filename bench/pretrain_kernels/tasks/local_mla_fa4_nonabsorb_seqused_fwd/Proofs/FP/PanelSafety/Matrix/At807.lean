import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At807

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At807

private def port_candidate_vcat_7  : RegionName := "candidate_vcat_7"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_25  : RegionName := "candidate_vbmm_25"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vcat_7 := port_candidate_vcat_7
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_25 := port_candidate_vbmm_25
  triton {
    r161_row = tl.arange($(rows))
    r161_col = tl.arange($(cols))
    r161_lane = tl.arange($(512))
    for r161_group in range($(1)) {
      r161_left = tl.load($(port_candidate_vcat_7) + ((((((r161_row[:, None] * $(512)) + r161_lane[None, :]) / $(512)) % $(96)) * $(576)) + (((r161_row[:, None] * $(512)) + r161_lane[None, :]) % $(512)) + $(110592)), dtype=tl.bfloat16)
      r161_right = tl.load($(port_candidate_vto_copy_5) + ((((((r161_lane[:, None] * $(1024)) + r161_col[None, :]) / $(128)) % $(8)) * $(131072)) + ((((r161_lane[:, None] * $(1024)) + r161_col[None, :]) % $(128)) * $(512)) + ((((r161_lane[:, None] * $(1024)) + r161_col[None, :]) / $(1024)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r161_value = tl.dot(r161_left, r161_right)
      r161_value = r161_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_25) + ((r161_group * $(98304)) + (r161_row[:, None] * $(1024)) + r161_col[None, :]), r161_value)
    }
  }

private theorem exact_source  : (code 96 1024).surfaceBody = slice body 807 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r161_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r161_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r161_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r161_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r161_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 1024) (groupFits : group < 1)
    (in0 : 165888 ≤ limits (port_candidate_vcat_7)) (in1 : 1048576 ≤ limits (port_candidate_vto_copy_5)) (out : 98304 ≤ limits (port_candidate_vbmm_25)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) (seed group s) := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

private theorem keep_axes (M : Algebra Word) (rows cols : Nat)  (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 807 4) s t := by
  let p := prepare M 96 1024 s
  have initial : Trace (model M) limits (axesCode 96 1024) s p.val :=
    ⟨p.property, prepare_safe M 96 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 96 1024 u) :
      ∃ t, Trace (model M) limits (workCode 96 1024) (seed g u) t ∧ Axes 96 1024 t := by
    let t := work M 96 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 96 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 96 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r161_group"
    (workCode 96 1024) 1 (fun _ u => Axes 96 1024 u) advance 0 (by decide) p.val
    (prepared M 96 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 96 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 plus16)
def Latent (s : State Word) := ∀ i < 165888, i % 576 < 512 → s.mem "candidate_vcat_7" i = bf ScoreWitness.keyLatent
def Weights (s : State Word) := MemoryAs s "candidate_vto_copy_5" 1048576
   (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
private def address {m n : Nat} (i : TileIndex [m,n]) := i.1.val * 1024 + i.2.1.val
private theorem injective_address (m n : Nat) (cols : n ≤ 1024) : Function.Injective (@address m n) := by
  intro x y same
  have hc := x.2.1.isLt
  have hd := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

def word (c : Nat) : FP.Value .bf16 := headLane Bool.false Bool.false

private theorem projected (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rowFit : rows ≤ 96) (colFit : cols ≤ 1024) (latent : Latent s) (weights : Weights s)
    (i : TileIndex [rows,cols]) : (work M rows cols s 0 axes).val.mem "candidate_vbmm_25" (address i) = bf (word i.2.1.val) := by
  simp only [work, Nat.zero_mul, Nat.zero_add]
  erw [State.scatter_readback (shape := [rows,cols]) "candidate_vbmm_25" address _ _ i (injective_address rows cols colFit)]
  try dsimp only
  have left (j : Fin 512) : (s.mem "candidate_vcat_7"
      ((i.1.val * 512 + j.val) / 512 % 96 * 576 + j.val % 512 + 110592)).read .bf16 = store16 ScoreWitness.keyLatent := by
    have hj := j.isLt
    rw [latent _ (by omega) (by omega),read_bf]
  have right (j : Fin 512) : (s.mem "candidate_vto_copy_5"
      ((j.val * 1024 + i.2.1.val) / 128 % 8 * 131072 + (j.val * 1024 + i.2.1.val) % 128 * 512 +
        (j.val * 1024 + i.2.1.val) / 1024 % 512 + 65536)).read .bf16 =
      store16 (DotWords.keyWeight (decide (False))) := by
    let addr := (j.val * 1024 + i.2.1.val) / 128 % 8 * 131072 + (j.val * 1024 + i.2.1.val) % 128 * 512 +
      (j.val * 1024 + i.2.1.val) / 1024 % 512 + 65536
    change (s.mem "candidate_vto_copy_5" addr).read .bf16 = _
    have hj := j.isLt
    have hc := i.2.1.isLt.trans_le colFit
    have fits : addr < 1048576 := by dsimp [addr]; omega
    rw [weights addr fits, read_bf]
    have adjusted : addr = i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + j.val + 65536 := by
      dsimp [addr]; omega
    have selects : (addr / 512 % 256 = 0 ∧ addr % 512 = 0) ↔ (False) := by
      have block : addr / 512 % 256 = i.2.1.val % 128 + 128 := by
        rw [adjusted]
        have quotient : (i.2.1.val / 128 * 131072 + i.2.1.val % 128 * 512 + j.val + 65536) / 512 =
              i.2.1.val / 128 * 256 + (i.2.1.val % 128 + 128) := by omega
        rw [quotient, Nat.mul_add_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      constructor
      · intro pair
        have impossible := pair.1
        rw [block] at impossible
        omega
      · intro contra
        exact contra.elim
    by_cases hit : False
    · rw [if_pos (selects.mpr hit),decide_eq_true hit]; rfl
    · rw [if_neg (fun known => hit (selects.mp known)),decide_eq_false hit]; rfl
  apply DotWords.projected_key M (by decide : 0 < 512) _ _ _ _
  · exact left
  · simpa using right 0
  · intro j hj
    simpa only [hj, and_false, decide_false, DotWords.keyWeight, Bool.false_eq_true, if_false] using right j

attribute [local irreducible] prepare work in
theorem execute_words (M : Algebra Word) (s : State Word) (input : Latent s) (weight : Weights s) :
    ∃ t, Trace (model M) limits (slice body 807 4) s t ∧ MemoryAs t "candidate_vbmm_25" 98304 (fun i => bf (word (i % 1024))) := by
  let a := prepare M 96 1024 s
  let axes := prepared M 96 1024 s
  let t := work M 96 1024 a.val 0 axes
  have init : Trace (model M) limits (axesCode 96 1024) s a.val := ⟨a.property, prepare_safe M 96 1024 s⟩
  have step : Trace (model M) limits (workCode 96 1024) (seed 0 a.val) t.val :=
    ⟨t.property,work_safe M 96 1024 a.val 0 axes (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have run := pin (init.concat (single_loop (model M) limits "r161_group" _ a.val t.val step)) (partition 96 1024).symm
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have l : Latent a.val := fun i hi active => (congrFun (congrFun same _) i).trans (input i hi active)
  have w : Weights a.val := fun i hi => (congrFun (congrFun same _) i).trans (weight i hi)
  refine ⟨t.val, pin run exact_source, flattenWords "candidate_vbmm_25" t.val (by decide : 0 < 1024)
    (fun j : Fin 1024 => bf (word j.val)) (rows := 96) ?_⟩
  intro i
  exact projected M 96 1024 a.val axes (by decide) (by decide) l w i
#axiomsClean execute_words

end At807
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At807
