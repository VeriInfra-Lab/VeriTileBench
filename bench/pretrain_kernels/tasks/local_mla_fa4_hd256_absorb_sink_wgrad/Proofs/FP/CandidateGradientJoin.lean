import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientJoinPlans
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientJoinPlans

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let lhs := Region.cast (plan stage).leftSource
  let rhs := Region.cast (plan stage).rightSource
  let dst := output stage
  match stage with
  | .key => triton {
      r132_z = tl.arange($(rows))
      r132_value = tl.where(((r132_z / $(2048)) % $(256)) < $(128), tl.load($(lhs) + ((((((r132_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (((r132_z / $(256)) % $(8)) * $(256)) + (r132_z % $(256))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((r132_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (((r132_z / $(256)) % $(8)) * $(256)) + (r132_z % $(256))), dtype=tl.bfloat16))
      r132_value = r132_value.to(tl.bfloat16)
      r132_value = tl.broadcast_to(r132_value, [$(rows)])
      tl.store($(dst) + r132_z, r132_value)
    }
  | .value => triton {
      r133_z = tl.arange($(rows))
      r133_value = tl.where(((r133_z / $(2048)) % $(256)) < $(128), tl.load($(lhs) + ((((((r133_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (((r133_z / $(256)) % $(8)) * $(256)) + (r133_z % $(256))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((r133_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (((r133_z / $(256)) % $(8)) * $(256)) + (r133_z % $(256))), dtype=tl.bfloat16))
      r133_value = r133_value.to(tl.bfloat16)
      r133_value = tl.broadcast_to(r133_value, [$(rows)])
      tl.store($(dst) + r133_z, r133_value)
    }
  | .pack => triton {
      r136_z = tl.arange($(rows))
      r136_value = tl.where(((r136_z / $(512)) % $(448)) < $(192), tl.load($(lhs) + ((((((((r136_z / $(229376)) % $(8)) * $(98304)) + ((((r136_z / $(512)) % $(448)) - $(0)) * $(512)) + (r136_z % $(512))) / $(98304)) % $(8)) * $(98304)) + ((((((r136_z / $(229376)) % $(8)) * $(192)) + (((r136_z / $(512)) % $(448)) - $(0))) % $(192)) * $(512)) + (r136_z % $(512))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((((r136_z / $(229376)) % $(8)) * $(131072)) + ((((r136_z / $(512)) % $(448)) - $(192)) * $(512)) + (r136_z % $(512))) / $(131072)) % $(8)) * $(131072)) + ((((((r136_z / $(229376)) % $(8)) * $(256)) + (((r136_z / $(512)) % $(448)) - $(192))) % $(256)) * $(512)) + (r136_z % $(512))), dtype=tl.bfloat16))
      r136_value = r136_value.to(tl.bfloat16)
      r136_value = tl.broadcast_to(r136_value, [$(rows)])
      tl.store($(dst) + r136_z, r136_value)
    }

private abbrev limits := WitnessInput.bounds

private def axisInstruction (rows : Nat) (stage : Stage) : ComputeStmt :=
  .assign .nat [rows] (plan stage).register (.alg (.arange rows))

private def initialCode (rows : Nat) (stage : Stage) : List ComputeStmt :=
  [axisInstruction rows stage, (plan stage).instruction rows]

private def writeCode (rows : Nat) (stage : Stage) : List ComputeStmt := (code rows stage).surfaceBody.drop 2

private theorem partition (rows : Nat) (stage : Stage) :
    initialCode rows stage ++ writeCode rows stage = (code rows stage).surfaceBody := by
  cases stage <;> rfl

private theorem code_exact (stage : Stage) :
    (code (size stage) stage).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset stage)).take 5 := by
  cases stage <;> rfl

private def indices (rows : Nat) (stage : Stage) (s : State Word) :=
  s.setReg (plan stage).register .nat [rows] (fun i => i.1.val)

private def values (rows : Nat) (stage : Stage) (s : State Word) :=
  (indices rows stage s).setReg (plan stage).result .bf16 [rows] ((plan stage).words rows (indices rows stage s))

private theorem ran_axis (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    step M (axisInstruction rows stage) s = some (indices rows stage s) := by
  simp [axisInstruction, indices, step, evalExpr, evalOp_unfold]

private theorem axis_ready (rows : Nat) (stage : Stage) (s : State Word) :
    (indices rows stage s).regs .nat [rows] (plan stage).register = some (fun i => i.1.val) := by
  simp [indices, State.setReg]

private theorem ran_read (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    step M ((plan stage).instruction rows) (indices rows stage s) = some (values rows stage s) :=
  (plan stage).read M rows (indices rows stage s) (axis_ready rows stage s)

private theorem ran_start (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (first : leftSize stage ≤ limits (Region.cast (plan stage).leftSource))
    (second : rightSize stage ≤ limits (Region.cast (plan stage).rightSource)) :
    Trace M limits (initialCode rows stage) s (values rows stage s) := by
  constructor
  · rw [initialCode, run, ran_axis]
    change run M [(plan stage).instruction rows] (indices rows stage s) = _
    rw [run, ran_read]
    change run M [] (values rows stage s) = _
    rw [run]
  · unfold initialCode
    apply Safety.traceSafeList_cons_of_step (t := indices rows stage s)
    · simp [axisInstruction, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
    · exact ran_axis M rows stage s
    · apply Safety.traceSafeList_cons_of_step (t := values rows stage s)
      · exact (plan stage).safe M rows (indices rows stage s) limits (axis_ready rows stage s)
          (fun i => (left_fit stage i).trans_le first) (fun i => (right_fit stage i).trans_le second)
      · exact ran_read M rows stage s
      · exact Safety.traceSafeList_nil _ _ _

private def finish (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (ready : s.regs .nat [rows] (plan stage).register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] (plan stage).result = some words) :
    {t : State Word // run (backend rest) (writeCode rows stage) s = some t} := by
  cases stage <;> simp only [plan] at ready loaded
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [writeCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded]
    try rfl

private theorem finish_safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (ready : s.regs .nat [rows] (plan stage).register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] (plan stage).result = some words)
    (fit : rows ≤ limits (output stage)) :
    Safety.traceSafeList (backend rest) limits (writeCode rows stage) s := by
  cases stage <;> simp only [plan, output] at ready loaded fit
  all_goals
    simp [writeCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    intro i
    exact i.isLt.trans_le fit

private theorem written (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (ready : s.regs .nat [rows] (plan stage).register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] (plan stage).result = some words)
    (zero : ∀ i, words i = store16 plus16) :
    MemoryAs (finish rest rows stage s ready words loaded).val (output stage) rows (fun _ => bf plus16) := by
  intro i live
  cases stage <;> simp only [finish, output]
  all_goals rw [dense_at rows _ _ _ i live, zero]
  all_goals rfl

attribute [local irreducible] Kernels.candidate finish values in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word)
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun _ => bf plus16))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (output stage) (size stage) (fun _ => bf plus16) := by
  let rows := size stage
  let seed := indices rows stage s
  let a := values rows stage s
  let words := (plan stage).words rows seed
  have distinct : (plan stage).register ≠ (plan stage).result := by
    cases stage <;> decide +kernel
  have ready : a.regs .nat [rows] (plan stage).register = some (fun i => i.1.val) := by
    unfold a values indices
    simp [State.setReg, distinct]
  have loaded : a.regs .bf16 [rows] (plan stage).result = some words := by
    unfold a values
    simp [State.setReg, words, seed]
  let t := finish rest rows stage a ready words loaded
  have beginning : Trace (backend rest) limits (initialCode rows stage) s a :=
    ran_start (backend rest) rows stage s (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
  have last : Trace (backend rest) limits (writeCode rows stage) a t.val :=
    ⟨t.property, finish_safe rest rows stage a ready words loaded (by cases stage <;> decide +kernel)⟩
  have result : MemoryAs t.val (output stage) rows (fun _ => bf plus16) := by
    apply written rest rows stage a ready words loaded
    intro i
    exact zero_word stage rows seed i left right
  exact ⟨t.val, pin (pin (beginning.concat last) (partition rows stage)) (code_exact stage), result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientJoin
