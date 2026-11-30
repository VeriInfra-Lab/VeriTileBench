import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.MappedOffset
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.WeightJoinInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm.AddressPlan (Offset)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private inductive Index where
  | lane
  | add (a b : Index)
  | sub (a : Index) (n : Nat)
  | map (a : Index) (plan : Offset)

private def Index.offset (i : Nat) : Index → Nat
  | .lane => i
  | .add a b => a.offset i + b.offset i
  | .sub a n => a.offset i - n
  | .map a plan => plan.evaluate (a.offset i)

private def Index.ast (rows : Nat) : Index → Op .nat [rows]
  | .lane => .ref .nat [rows] "r72_z"
  | .add a b => .add .nat (.consSame .nil) (a.ast rows) (b.ast rows)
  | .sub a n => .sub .nat .scalarR (a.ast rows) (.constNat n)
  | .map a plan => MappedOffset.address (a.ast rows) plan

private theorem eval_index (M : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val)) (expr : Index) :
    FP.Structural.evalOp M none (expr.ast rows) s = some (fun i => expr.offset i.1.val) := by
  induction expr with
  | lane => rw [Index.ast, evalOp_unfold]; exact ready
  | add a b ea eb =>
    rw [Index.ast, evalOp_unfold]
    change (do
      let av ← FP.Structural.evalOp M none (a.ast rows) s
      let bv ← FP.Structural.evalOp M none (b.ast rows) s
      pure (bop (numeric M none .add .nat) (.consSame .nil) av bv)) = _
    rw [ea, eb]
    rfl
  | sub a n ea =>
    rw [Index.ast, evalOp_unfold]
    change (do
      let av ← FP.Structural.evalOp M none (a.ast rows) s
      let nv ← FP.Structural.evalOp M none (.constNat n) s
      pure (bop (numeric M none .sub .nat) .scalarR av nv)) = _
    rw [ea, show FP.Structural.evalOp M none (.constNat n) s = some (fun _ => n) by
      rw [evalOp_unfold]]
    rfl
  | map a plan ea =>
    exact MappedOffset.evaluate M none s (a.ast rows) _ ea plan

private theorem safe_index (M : Algebra Word) (rows : Nat) (s : State Word)
    (b : RegionName → Nat) (expr : Index) :
    Safety.safeOp M none b s (expr.ast rows) := by
  induction expr with
  | lane => rw [Index.ast, Safety.safeOp.eq_def]; trivial
  | add _ _ a c => rw [Index.ast, Safety.safeOp.eq_def]; exact ⟨a, c⟩
  | sub _ _ a =>
    rw [Index.ast, Safety.safeOp.eq_def]
    exact ⟨a, by rw [Safety.safeOp.eq_def]; change True; trivial⟩
  | map _ plan a => exact MappedOffset.address_safe M none s b _ a plan

private def page := Index.map .lane (.remainder (.quotient .lane 458752) 2)
private def headBlock := Index.map .lane (.remainder (.quotient .lane 57344) 8)
private def pos := Index.map .lane (.remainder (.quotient .lane 448) 128)
private def headCol := Index.map .lane (.remainder .lane 448)
private def scaled (a : Index) (stride : Nat) := a.map (.times .lane stride)
private def batchHead : Index := (scaled page 262144).add (scaled headBlock 32768)

private def grouped (a : Index) : Index :=
  .map a (.times (.remainder (.quotient .lane 32768) 16) 32768)

private def content : Index :=
  let c := headCol.sub 0
  let x := (batchHead.add (scaled c 128)).add pos
  let y := ((scaled page 2048).add (scaled headBlock 256)).add c
  ((grouped x).add (y.map (.times (.remainder .lane 256) 128))).add pos

private def rotary : Index :=
  let x := (batchHead.add (scaled pos 256)).add (headCol.sub 192)
  ((grouped x).add (x.map (.times (.remainder (.quotient .lane 256) 128) 256))).add
    (x.map (.remainder .lane 256))

private abbrev firstRegion : Region .bf16 := ⟨"vbmm_4"⟩
private abbrev secondRegion : Region .bf16 := ⟨"vbmm_2"⟩

private def choose (rows : Nat) : Op .bool [rows] := .lt .nat .scalarR (headCol.ast rows) (.constNat 192)
private def first (rows : Nat) := MappedOffset.load firstRegion (content.ast rows) .lane
private def second (rows : Nat) := MappedOffset.load secondRegion (rotary.ast rows) .lane

def instruction (rows : Nat) : ComputeStmt :=
  .assign .bf16 [rows] "r72_value" (.alg (.where (choose rows) (first rows) (second rows)))

theorem source_exact :
    [instruction 917504] = (Kernels.original.surfaceBody.drop 384).take 1 := rfl

def words (rows : Nat) (s : State Word) : Values Word .bf16 [rows] :=
  fun i =>
    if i.1.val % 448 < 192 then (s.mem "vbmm_4" (content.offset i.1.val)).read .bf16
    else (s.mem "vbmm_2" (rotary.offset i.1.val)).read .bf16

private theorem evaluate_mask (M : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val)) :
    FP.Structural.evalOp M none (choose rows) s = some (fun i => decide (i.1.val % 448 < 192)) := by
  rw [choose, evalOp_unfold]
  change (do
    let compare ← numericLt M none .nat
    let a ← FP.Structural.evalOp M none (headCol.ast rows) s
    let n ← FP.Structural.evalOp M none (.constNat 192) s
    pure (bop compare .scalarR a n)) = _
  rw [eval_index M rows s ready headCol, show FP.Structural.evalOp M none (.constNat 192) s =
    some (fun _ => 192) by rw [evalOp_unfold]]
  rfl

private theorem evaluate (M : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val)) :
    FP.Structural.evalOp M none (.where (choose rows) (first rows) (second rows)) s =
      some (words rows s) := by
  rw [evalOp_unfold]
  change (do
    let select ← FP.Structural.evalOp M none (choose rows) s
    let a ← FP.Structural.evalOp M none (first rows) s
    let b ← FP.Structural.evalOp M none (second rows) s
    pure (fun i => if select i then a i else b i)) = _
  rw [evaluate_mask M rows s ready, first, second,
    MappedOffset.load_eval M none s firstRegion (content.ast rows) _ (eval_index M rows s ready content) .lane,
    MappedOffset.load_eval M none s secondRegion (rotary.ast rows) _ (eval_index M rows s ready rotary) .lane]
  exact congrArg some (funext (fun i => by
    change (if decide (i.1.val % 448 < 192) = Bool.true then (s.mem "vbmm_4" (content.offset i.1.val)).read .bf16
      else (s.mem "vbmm_2" (rotary.offset i.1.val)).read .bf16) = words rows s i
    simp only [decide_eq_true_eq, words]))

theorem read (M : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val)) :
    step M (instruction rows) s = some (s.setReg "r72_value" .bf16 [rows] (words rows s)) := by
  simp only [instruction, step, evalExpr, evaluate M rows s ready, Option.bind_some]
  try rfl

private theorem content_bound_values (group lane row : Nat) :
    group % 16 * 32768 + lane % 256 * 128 + row % 128 < 524288 := by omega

private theorem rotary_bound_values (group row lane : Nat) :
    group % 16 * 32768 + row % 128 * 256 + lane % 256 < 524288 := by omega

private theorem content_bound (i : Nat) : content.offset i < 524288 := by
  let c := headCol.sub 0
  let x := (batchHead.add (scaled c 128)).add pos
  let y := ((scaled page 2048).add (scaled headBlock 256)).add c
  exact content_bound_values (x.offset i / 32768) (y.offset i) (i / 448)

private theorem rotary_bound (i : Nat) : rotary.offset i < 524288 := by
  let x := (batchHead.add (scaled pos 256)).add (headCol.sub 192)
  exact rotary_bound_values (x.offset i / 32768) (x.offset i / 256) (x.offset i)

theorem safe (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (ready : s.regs .nat [rows] "r72_z" = some (fun i => i.1.val))
    (firstFits : 524288 ≤ b "vbmm_4") (secondFits : 524288 ≤ b "vbmm_2") :
    Safety.stepSafe M b (instruction rows) s := by
  simp only [instruction, Safety.stepSafe, Safety.safeExpr]
  rw [Safety.safeOp.eq_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [choose, Safety.safeOp.eq_def]
    exact ⟨safe_index M rows s b headCol, by rw [Safety.safeOp.eq_def]; change True; trivial⟩
  · exact MappedOffset.load_safe M none s b firstRegion (content.ast rows) _
      (eval_index M rows s ready content) (safe_index M rows s b content) .lane
      (fun i => (content_bound i.1.val).trans_le firstFits)
  · exact MappedOffset.load_safe M none s b secondRegion (rotary.ast rows) _
      (eval_index M rows s ready rotary) (safe_index M rows s b rotary) .lane
      (fun i => (rotary_bound i.1.val).trans_le secondFits)

theorem first_word (rows : Nat) (s : State Word) (live : 0 < rows) :
    words rows s (⟨0, live⟩, PUnit.unit) = (s.mem "vbmm_4" 0).read .bf16 := by
  unfold words
  rw [if_pos (show (0 : Nat) % 448 < 192 by decide)]
  change (s.mem "vbmm_4" (content.offset 0)).read .bf16 = _
  rw [show content.offset 0 = 0 by decide +kernel]

#axiomsClean source_exact
#axiomsClean read
#axiomsClean safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.WeightJoinInput
