import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatIndex
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ConcatBlock

open VeriTile Triton FP.Structural ConcatIndex
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] List.finRange TileShape.allIndices

structure Layout where
  laneRegister : RegName
  valueRegister : RegName
  headRegion : Region .bf16
  rotaryRegion : Region .bf16
  output : Region .bf16
  head : Offset
  rotary : Offset
  registersDistinct : laneRegister ≠ valueRegister

def query : Layout :=
  ⟨"r66_z", "r66_value", ⟨"vmm_1"⟩, ⟨"vcat_2"⟩, ⟨"vcat_4"⟩,
    headOffset 196608 1536 192, queryRotary, by decide⟩

def key : Layout :=
  ⟨"r67_z", "r67_value", ⟨"vmm_3"⟩, ⟨"vcat_3"⟩, ⟨"vcat_5"⟩,
    headOffset 262144 2048 256, keyRotary, by decide⟩

private def start (rows : Nat) (p : Layout) : List ComputeStmt :=
  [.assign .nat [rows] p.laneRegister (.alg (.arange rows))]

private def selection (rows : Nat) (p : Layout) : ComputeExpr .bf16 [rows] :=
  choose rows p.laneRegister p.headRegion p.rotaryRegion p.head p.rotary

private def bind (rows : Nat) (p : Layout) : List ComputeStmt :=
  [.assign .bf16 [rows] p.valueRegister (selection rows p)]

private def finish (rows : Nat) (p : Layout) : List ComputeStmt :=
  let value := Op.ref .bf16 [rows] p.valueRegister
  [.assign .bf16 [rows] p.valueRegister
      (.alg (.castFloat .bf16 .bf16 (.withPrecision .bf16 .fp32 value))),
    .assign .bf16 [rows] p.valueRegister (.alg value),
    .store .bf16 [rows] (.region p.output (.ref .nat [rows] p.laneRegister)) (.alg value) .none]

def program (rows : Nat) (p : Layout) : List ComputeStmt :=
  start rows p ++ (bind rows p ++ finish rows p)

def atLane (p : Layout) (s : State Word) (i : Nat) : Cell Word :=
  .mk .bf16 (if i % 192 < 128 then
    (s.mem (Region.cast p.headRegion) (p.head.atLane i)).read .bf16
    else (s.mem (Region.cast p.rotaryRegion) (p.rotary.atLane i)).read .bf16)

private def axes (rows : Nat) (p : Layout) (s : State Word) : State Word :=
  s.setReg p.laneRegister .nat [rows] (fun i => i.1.val)

private def packedValues (rows : Nat) (p : Layout) (s : State Word) : Values Word .bf16 [rows] :=
  fun i => (atLane p s i.1.val).read .bf16

private def prepared (rows : Nat) (p : Layout) (s : State Word) : State Word :=
  (axes rows p s).setReg p.valueRegister .bf16 [rows] (packedValues rows p s)

def result (rows : Nat) (p : Layout) (s : State Word) : State Word :=
  (TileShape.allIndices [rows]).foldl
    (fun t i => t.write (Region.cast p.output) i.1.val (atLane p s i.1.val))
    (prepared rows p s)

private theorem index_ready (rows : Nat) (p : Layout) (s : State Word) :
    (axes rows p s).regs .nat [rows] p.laneRegister = some (fun i => i.1.val) := by
  simp [axes, State.setReg]

private theorem read_selection (rest : Algebra Word) (rows : Nat) (p : Layout) (s : State Word) :
    evalExpr (model rest) (selection rows p) (axes rows p s) = some (packedValues rows p s) := by
  rw [selection, choose_eval (model rest) rows p.laneRegister _ (index_ready rows p s)]
  rfl

private theorem start_run (rest : Algebra Word) (rows : Nat) (p : Layout) (s : State Word) :
    run (model rest) (start rows p) s = some (axes rows p s) := by
  simp [start, axes, run, step, evalExpr, evalOp_unfold]

private theorem start_traced (rest : Algebra Word) (rows : Nat) (p : Layout)
    (limits : RegionName → Nat) (s : State Word) :
    Trace (model rest) limits (start rows p) s (axes rows p s) := by
  constructor
  · exact start_run rest rows p s
  · simp [start, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def,
      step, evalExpr, evalOp_unfold, Safety.safeCompute, Safety.safeMask, Safety.safeAddress]

private theorem bind_run (rest : Algebra Word) (rows : Nat) (p : Layout) (s : State Word) :
    run (model rest) (bind rows p) (axes rows p s) = some (prepared rows p s) := by
  have read := read_selection rest rows p s
  simp only [selection] at read
  simp [bind, prepared, run, step, selection, read]

private theorem bind_traced (rest : Algebra Word) (rows : Nat) (p : Layout)
    (limits : RegionName → Nat) (s : State Word)
    (leftFits : ∀ i : Fin rows, p.head.atLane i.val < limits (Region.cast p.headRegion))
    (rightFits : ∀ i : Fin rows, p.rotary.atLane i.val < limits (Region.cast p.rotaryRegion)) :
    Trace (model rest) limits (bind rows p) (axes rows p s) (prepared rows p s) := by
  have read := read_selection rest rows p s
  simp only [selection] at read
  have safe := choose_safe (model rest) rows p.laneRegister _ (index_ready rows p s)
    p.headRegion p.rotaryRegion p.head p.rotary limits leftFits rightFits
  constructor
  · exact bind_run rest rows p s
  · simp [bind, Safety.traceSafeList, Safety.stepSafe, step, read, selection, safe]

private theorem cast_same (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (model rest).cast p .bf16 .bf16 w = w := rfl

private theorem prepared_lanes (rows : Nat) (p : Layout) (s : State Word) :
    (prepared rows p s).regs .nat [rows] p.laneRegister = some (fun i => i.1.val) := by
  simp [prepared, axes, State.setReg, p.registersDistinct]

private theorem prepared_values (rows : Nat) (p : Layout) (s : State Word) :
    (prepared rows p s).regs .bf16 [rows] p.valueRegister = some (packedValues rows p s) := by
  simp [prepared, State.setReg]

private theorem no_extra_assignment (rows : Nat) (p : Layout) (s : State Word) :
    (prepared rows p s).setReg p.valueRegister .bf16 [rows] (packedValues rows p s) =
      prepared rows p s := by
  unfold prepared
  cases s
  simp only [axes, State.setReg]
  congr 1
  funext dtype shape name
  by_cases same : name = p.valueRegister <;> simp [same]

private theorem finish_run (rest : Algebra Word) (rows : Nat) (p : Layout) (s : State Word) :
    run (model rest) (finish rows p) (prepared rows p s) = some (result rows p s) := by
  have unchanged := no_extra_assignment rows p s
  have lanes := prepared_lanes rows p s
  have data := prepared_values rows p s
  simp [finish, result, run, step, evalExpr, evalOp_unfold, cast_same, data, lanes, unchanged,
    store, Region.cast, ofFloat, toFloat]
  rfl

private theorem finish_traced (rest : Algebra Word) (rows : Nat) (p : Layout)
    (limits : RegionName → Nat) (s : State Word) (out : rows ≤ limits (Region.cast p.output)) :
    Trace (model rest) limits (finish rows p) (prepared rows p s) (result rows p s) := by
  have unchanged := no_extra_assignment rows p s
  have lanes := prepared_lanes rows p s
  have data := prepared_values rows p s
  constructor
  · exact finish_run rest rows p s
  · simp [finish, Safety.traceSafeList, Safety.stepSafe, Safety.safeCompute, Safety.safeExpr,
      Safety.safeOp.eq_def, Safety.safeMask, Safety.safeAddress, Safety.addressSafe, Safety.maskActive,
      step, evalExpr, evalOp_unfold, cast_same, data, lanes, unchanged, Region.cast, ofFloat, toFloat, store]
    intro row
    exact row.isLt.trans_le out

theorem ran (rest : Algebra Word) (rows : Nat) (p : Layout) (s : State Word) :
    run (model rest) (program rows p) s = some (result rows p s) := by
  rw [program, run_append, start_run]
  change run (model rest) (bind rows p ++ finish rows p) (axes rows p s) = _
  rw [run_append, bind_run]
  exact finish_run rest rows p s

theorem trace (rest : Algebra Word) (rows : Nat) (p : Layout) (limits : RegionName → Nat)
    (s : State Word) (leftFits : ∀ i : Fin rows, p.head.atLane i.val < limits (Region.cast p.headRegion))
    (rightFits : ∀ i : Fin rows, p.rotary.atLane i.val < limits (Region.cast p.rotaryRegion))
    (out : rows ≤ limits (Region.cast p.output)) :
    Trace (model rest) limits (program rows p) s (result rows p s) :=
  (start_traced rest rows p limits s).concat
    ((bind_traced rest rows p limits s leftFits rightFits).concat (finish_traced rest rows p limits s out))

theorem readback (rows : Nat) (p : Layout) (s : State Word) (i : Nat) (inside : i < rows) :
    (result rows p s).mem (Region.cast p.output) i = atLane p s i := by
  unfold result
  exact VeriTile.Triton.FP.PointwiseScratch.dense_at rows (Region.cast p.output) _ _ i inside

theorem frame (rows : Nat) (p : Layout) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ Region.cast p.output ∨ rows ≤ i) :
    (result rows p s).mem r i = s.mem r i := by
  unfold result
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (Region.cast p.output) _ _ r i outside


#axiomsClean ran
#axiomsClean trace
#axiomsClean readback
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ConcatBlock
