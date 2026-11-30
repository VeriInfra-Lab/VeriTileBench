import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateWeightPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.MappedOffset
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateGradientOutputStore

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_sink_wgrad
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm.AddressPlan (Offset)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_14 : RegionName := "candidate_vcat_14"
  let out : RegionName := "out"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vcat_14) + ((((((((z / $(512)) % $(2048)) * $(512)) + (z % $(512))) / $(131072)) % $(8)) * $(131072)) + ((((z / $(512)) % $(2048)) % $(256)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out) + z, value)
  }

theorem source :
    (code 1048576).surfaceBody = (Kernels.candidate.surfaceBody.drop 907).take 4 := rfl

private def position : Offset :=
  let row := Offset.remainder (.quotient .lane 512) 2048
  let flat := Offset.plus (.times row 512) (.remainder .lane 512)
  .plus (.plus (.times (.remainder (.quotient flat 131072) 8) 131072)
    (.times (.remainder row 256) 512)) (.remainder .lane 512)

private theorem fit_address (i : Nat) : position.evaluate i < 1048576 := by
  let page := (i / 512 % 2048 * 512 + i % 512) / 131072
  let head := i / 512 % 2048
  have fit (a b c : Nat) : a % 8 * 131072 + b % 256 * 512 + c % 512 < 1048576 := by omega
  exact fit page head i

private def axisCode (rows : Nat) : ComputeStmt := .assign .nat [rows] "z" (.alg (.arange rows))
private def base (rows : Nat) : Op .nat [rows] := .ref .nat [rows] "z"
private abbrev inputRegion : Region .bf16 := ⟨"candidate_vcat_14"⟩

private def readCode (rows : Nat) : ComputeStmt :=
  .assign .bf16 [rows] "value" (.alg (MappedOffset.load inputRegion (base rows) position))

private def finishCode (rows : Nat) := (code rows).surfaceBody.drop 2

private theorem partition (rows : Nat) :
    [axisCode rows, readCode rows] ++ finishCode rows = (code rows).surfaceBody := rfl

private def indices (rows : Nat) (s : State Word) := s.setReg "z" .nat [rows] (fun i => i.1.val)

private def loaded (rows : Nat) (s : State Word) := (indices rows s).setReg "value" .bf16 [rows]
  (fun i => (s.mem "candidate_vcat_14" (position.evaluate i.1.val)).read .bf16)

private theorem ran_axis (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (axisCode rows) s = some (indices rows s) := by
  simp [axisCode, indices, step, evalExpr, evalOp_unfold]

private theorem base_ready (M : Algebra Word) (rows : Nat) (s : State Word) :
    FP.Structural.evalOp M none (base rows) (indices rows s) = some (fun i => i.1.val) := by
  simp [base, indices, State.setReg, evalOp_unfold]

private theorem ran_read (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (readCode rows) (indices rows s) = some (loaded rows s) := by
  have got := MappedOffset.load_eval M none (indices rows s) inputRegion (base rows)
    (fun i => i.1.val) (base_ready M rows s) position
  rw [readCode, step, evalExpr, got]
  rfl

private theorem safe_read (M : Algebra Word) (rows : Nat) (s : State Word)
    (fitsInput : 1048576 ≤ limits "candidate_vcat_14") :
    Safety.stepSafe M limits (readCode rows) (indices rows s) := by
  have baseSafe : Safety.safeOp M none limits (indices rows s) (base rows) := by
    simp [base, Safety.safeOp.eq_def]
  simpa only [readCode, Safety.stepSafe, Safety.safeExpr] using
    MappedOffset.load_safe M none (indices rows s) limits inputRegion (base rows) (fun i => i.1.val)
      (base_ready M rows s) baseSafe position (fun i => (fit_address i.1.val).trans_le fitsInput)

private theorem through_load (M : Algebra Word) (rows : Nat) (s : State Word)
    (fitsInput : 1048576 ≤ limits "candidate_vcat_14") :
    Trace M limits [axisCode rows, readCode rows] s (loaded rows s) := by
  constructor
  · rw [run, ran_axis]
    change run M [readCode rows] (indices rows s) = _
    rw [run, ran_read]
    change run M [] (loaded rows s) = _
    rw [run]
  · rw [Safety.traceSafeList_cons]
    refine ⟨?_, fun t ran => ?_⟩
    · simp [axisCode, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
    · rw [ran_axis] at ran
      obtain rfl := Option.some.inj ran
      rw [Safety.traceSafeList_cons]
      exact ⟨safe_read M rows s fitsInput, fun t _ => Safety.traceSafeList_nil _ _ t⟩

private def finish (M : Algebra Word) (rows : Nat) (s : State Word)
    (axisReady : s.regs .nat [rows] "z" = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (valueReady : s.regs .bf16 [rows] "value" = some words) :
    {t : State Word // run M (finishCode rows) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, axisReady, valueReady]
  try rfl

private theorem finish_safe (M : Algebra Word) (rows : Nat) (s : State Word)
    (axisReady : s.regs .nat [rows] "z" = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (valueReady : s.regs .bf16 [rows] "value" = some words)
    (fitsOutput : rows ≤ limits "out") : Safety.traceSafeList M limits (finishCode rows) s := by
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, axisReady, valueReady,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le fitsOutput

private theorem finish_word (M : Algebra Word) (rows : Nat) (s : State Word)
    (axisReady : s.regs .nat [rows] "z" = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (valueReady : s.regs .bf16 [rows] "value" = some words)
    (live : 0 < rows) (value : FP.Value .bf16)
    (first : words (⟨0, live⟩, PUnit.unit) = (bf value).read .bf16) :
    (finish M rows s axisReady words valueReady).val.mem "out" 0 = bf value := by
  simp only [finish]
  rw [dense_at rows "out" _ _ 0 live, first, read_bf]
  rfl

attribute [local irreducible] finish loaded in
private theorem execute_at (M : Algebra Word) (s : State Word) (value : FP.Value .bf16)
    (rows : Nat) (live : 0 < rows) (fits : rows ≤ limits "out")
    (contents : s.mem "candidate_vcat_14" 0 = bf value) :
    ∃ t, Trace M limits (code rows).surfaceBody s t ∧ t.mem "out" 0 = bf value := by
  let words : Values Word .bf16 [rows] :=
    fun i => (s.mem "candidate_vcat_14" (position.evaluate i.1.val)).read .bf16
  have axisReady : (loaded rows s).regs .nat [rows] "z" = some (fun i => i.1.val) := by
    unfold loaded indices
    simp [State.setReg]
  have valueReady : (loaded rows s).regs .bf16 [rows] "value" = some words := by
    unfold loaded
    simp [State.setReg, words]
  let result := finish M rows _ axisReady words valueReady
  have first := through_load M rows s (by decide +kernel)
  have last : Trace M limits (finishCode rows) (loaded rows s) result.val :=
    ⟨result.property, finish_safe M rows _ axisReady words valueReady fits⟩
  have combined : Trace M limits (code rows).surfaceBody s result.val :=
    pin (first.concat last) (partition rows)
  have word : words (⟨0, live⟩, PUnit.unit) = (bf value).read .bf16 := by
    have atZero : position.evaluate 0 = 0 := by decide +kernel
    dsimp only [words]
    rw [atZero, contents]
  exact ⟨result.val, combined, finish_word M rows _ axisReady words valueReady live value word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word) (value : FP.Value .bf16)
    (contents : s.mem "candidate_vcat_14" 0 = bf value) :
    ∃ t, Trace M limits ((Kernels.candidate.surfaceBody.drop 907).take 4) s t ∧
      t.mem "out" 0 = bf value := by
  obtain ⟨t, ran, written⟩ := execute_at M s value 1048576 (by decide) (by decide +kernel) contents
  exact ⟨t, pin ran source, written⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateGradientOutputStore
