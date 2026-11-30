import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WeightJoinInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceWeightBoundaries

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | scale
  | join
  | write

structure Layout where
  offset : Nat
  count : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Stage → Layout
  | .scale => ⟨374, 5, 262144, "vto_copy_26", 264192, "", 0, "vmul_21"⟩
  | .join => ⟨383, 5, 917504, "vbmm_4", 524288, "vbmm_2", 524288, "vcat_5"⟩
  | .write => ⟨396, 4, 1835008, "vmm_6", 1835008, "", 0, "out"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vto_copy_26_ptr : RegionName := "vto_copy_26"
  let vmul_21_ptr : RegionName := "vmul_21"
  let vbmm_4_ptr : RegionName := "vbmm_4"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vcat_5_ptr : RegionName := "vcat_5"
  let vmm_6_ptr : RegionName := "vmm_6"
  let out_ptr : RegionName := "out"
  match stage with
  | .scale => triton {
      r70_z = tl.arange($(rows))
      r70_value = (tl.load($(vto_copy_26_ptr) + ((((r70_z / $(131072)) % $(2)) * $(132096)) + (((r70_z / $(16384)) % $(8)) * $(16512)) + (((r70_z / $(128)) % $(128)) * $(129)) + (r70_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.0625, tl.bfloat16))
      r70_value = r70_value.to(tl.bfloat16)
      r70_value = tl.broadcast_to(r70_value, [$(rows)])
      tl.store($(vmul_21_ptr) + r70_z, r70_value)
    }
  | .join => triton {
      r72_z = tl.arange($(rows))
      r72_value = tl.where((r72_z % $(448)) < $(192), tl.load($(vbmm_4_ptr) + ((((((((r72_z / $(458752)) % $(2)) * $(262144)) + (((r72_z / $(57344)) % $(8)) * $(32768)) + (((r72_z % $(448)) - $(0)) * $(128)) + ((r72_z / $(448)) % $(128))) / $(32768)) % $(16)) * $(32768)) + ((((((r72_z / $(458752)) % $(2)) * $(2048)) + (((r72_z / $(57344)) % $(8)) * $(256)) + ((r72_z % $(448)) - $(0))) % $(256)) * $(128)) + ((r72_z / $(448)) % $(128))), dtype=tl.bfloat16), tl.load($(vbmm_2_ptr) + ((((((((r72_z / $(458752)) % $(2)) * $(262144)) + (((r72_z / $(57344)) % $(8)) * $(32768)) + (((r72_z / $(448)) % $(128)) * $(256)) + ((r72_z % $(448)) - $(192))) / $(32768)) % $(16)) * $(32768)) + (((((((r72_z / $(458752)) % $(2)) * $(262144)) + (((r72_z / $(57344)) % $(8)) * $(32768)) + (((r72_z / $(448)) % $(128)) * $(256)) + ((r72_z % $(448)) - $(192))) / $(256)) % $(128)) * $(256)) + (((((r72_z / $(458752)) % $(2)) * $(262144)) + (((r72_z / $(57344)) % $(8)) * $(32768)) + (((r72_z / $(448)) % $(128)) * $(256)) + ((r72_z % $(448)) - $(192))) % $(256))), dtype=tl.bfloat16))
      r72_value = r72_value.to(tl.bfloat16)
      r72_value = tl.broadcast_to(r72_value, [$(rows)])
      tl.store($(vcat_5_ptr) + r72_z, r72_value)
    }
  | .write => triton {
      z = tl.arange($(rows))
      value = tl.load($(vmm_6_ptr) + ((((z / $(512)) % $(3584)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
      value = tl.broadcast_to(value, [$(rows)])
      tl.store($(out_ptr) + z, value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((Kernels.original.surfaceBody.drop (layout stage).offset).take (layout stage).count) := by
  cases stage <;> rfl

private def joinAxis (rows : Nat) : ComputeStmt := .assign .nat [rows] "r72_z" (.alg (.arange rows))
private def joinPrefix (rows : Nat) : List ComputeStmt := [joinAxis rows, WeightJoinInput.instruction rows]
private def joinFinishCode (rows : Nat) : List ComputeStmt := ((code rows .join).surfaceBody.drop 2)

private theorem join_layout (rows : Nat) :
    joinPrefix rows ++ joinFinishCode rows = (code rows .join).surfaceBody := rfl

private def joinSeed (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r72_z" .nat [rows] (fun i => i.1.val)

private theorem join_ready (rows : Nat) (s : State Word) :
    (joinSeed rows s).regs .nat [rows] "r72_z" = some (fun i => i.1.val) := by
  simp [joinSeed, State.setReg]

private def joinLoaded (rows : Nat) (s : State Word) : State Word :=
  (joinSeed rows s).setReg "r72_value" .bf16 [rows] (WeightJoinInput.words rows (joinSeed rows s))

private theorem ran_axis (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (joinAxis rows) s = some (joinSeed rows s) := by
  simp [joinAxis, joinSeed, step, evalExpr, evalOp_unfold]

private theorem ran_join_load (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (WeightJoinInput.instruction rows) (joinSeed rows s) = some (joinLoaded rows s) :=
  WeightJoinInput.read M rows (joinSeed rows s) (join_ready rows s)

private theorem ran_join_prefix (M : Algebra Word) (rows : Nat) (s : State Word) :
    run M (joinPrefix rows) s = some (joinLoaded rows s) := by
  rw [joinPrefix, run, ran_axis]
  change run M [WeightJoinInput.instruction rows] (joinSeed rows s) = _
  rw [run, ran_join_load]
  change run M [] (joinLoaded rows s) = _
  rw [run]

private theorem loaded_axis (rows : Nat) (s : State Word) :
    (joinLoaded rows s).regs .nat [rows] "r72_z" = some (fun i => i.1.val) := by
  simp [joinLoaded, joinSeed, State.setReg]

private theorem loaded_words (rows : Nat) (s : State Word) :
    (joinLoaded rows s).regs .bf16 [rows] "r72_value" =
      some (WeightJoinInput.words rows (joinSeed rows s)) := by
  simp [joinLoaded, State.setReg]

def joinFinish (rest : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (value : s.regs .bf16 [rows] "r72_value" = some words) :
    {t : State Word // run (model rest) (joinFinishCode rows) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [joinFinishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, value]
  try rfl

private theorem join_finish_safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (value : s.regs .bf16 [rows] "r72_value" = some words)
    (b : RegionName → Nat) (write : rows ≤ b "vcat_5") :
    Safety.traceSafeList (model rest) b (joinFinishCode rows) s := by
  simp [joinFinishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, value,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le write

attribute [local irreducible] joinLoaded joinFinish in
def joinEvaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows .join).surfaceBody s = some t} := by
  let t := joinFinish rest rows (joinLoaded rows s) (loaded_axis rows s) _ (loaded_words rows s)
  refine ⟨t.val, ?_⟩
  rw [← join_layout, run_append, ran_join_prefix]
  change run (model rest) (joinFinishCode rows) (joinLoaded rows s) = some t.val
  exact t.property

attribute [local irreducible] joinLoaded joinFinish in
private theorem join_safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (left : 524288 ≤ b "vbmm_4") (right : 524288 ≤ b "vbmm_2") (write : rows ≤ b "vcat_5") :
    Safety.traceSafeList (model rest) b (code rows .join).surfaceBody s := by
  let t := joinFinish rest rows (joinLoaded rows s) (loaded_axis rows s) _ (loaded_words rows s)
  have start : Trace (model rest) b (joinPrefix rows) s (joinLoaded rows s) := by
    constructor
    · exact ran_join_prefix (model rest) rows s
    · rw [joinPrefix, Safety.traceSafeList_cons]
      refine ⟨?_, fun a ran => ?_⟩
      · simp [joinAxis, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
      · rw [ran_axis (model rest) rows s] at ran
        obtain rfl := Option.some.inj ran
        rw [Safety.traceSafeList_cons]
        exact ⟨WeightJoinInput.safe (model rest) rows _ b (join_ready rows s) left right,
          fun x _ => Safety.traceSafeList_nil _ _ x⟩
  have tail : Trace (model rest) b (joinFinishCode rows) (joinLoaded rows s) t.val :=
    ⟨t.property, join_finish_safe rest rows _ (loaded_axis rows s) _ (loaded_words rows s) b write⟩
  have total : Trace (model rest) b (code rows .join).surfaceBody s t.val :=
    join_layout rows ▸ start.concat tail
  exact total.safe

def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model rest) (code rows stage).surfaceBody s = some t} := by
  cases stage
  case join => exact joinEvaluate rest rows s
  all_goals
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ (layout stage).rows)
    (left : (layout stage).leftSize ≤ limits (layout stage).left)
    (right : (layout stage).rightSize ≤ limits (layout stage).right)
    (write : rows ≤ limits (layout stage).output) :
    Safety.traceSafeList (model rest) limits (code rows stage).surfaceBody s := by
  cases stage
  case join => exact join_safe rest rows s limits left right write
  all_goals simp only [layout] at fits left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro i
    try intro j
    try have inside := i.isLt
    try have lane := j.isLt
    first
    | exact inside.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ left
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word) :
    Trace (model rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop (layout stage).offset).take (layout stage).count) s
      (evaluate rest (layout stage).rows stage s).val := by
  rw [← source stage]
  exact ⟨(evaluate ..).property,
    safe rest (layout stage).rows stage s WitnessInput.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceWeightBoundaries
