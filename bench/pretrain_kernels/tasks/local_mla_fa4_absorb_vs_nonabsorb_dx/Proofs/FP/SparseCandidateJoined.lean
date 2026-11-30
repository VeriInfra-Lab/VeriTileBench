import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientJoinPlans
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateSecondAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateJoined

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx.CandidateGradientJoinPlans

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
  | .query => triton {
      r132_z = tl.arange($(rows))
      r132_value = tl.where(((r132_z / $(1536)) % $(256)) < $(128), tl.load($(lhs) + ((((((r132_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(1536)) + (((r132_z / $(192)) % $(8)) * $(192)) + (r132_z % $(192))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((r132_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(1536)) + (((r132_z / $(192)) % $(8)) * $(192)) + (r132_z % $(192))), dtype=tl.bfloat16))
      r132_value = r132_value.to(tl.bfloat16)
      r132_value = tl.broadcast_to(r132_value, [$(rows)])
      tl.store($(dst) + r132_z, r132_value)
    }
  | .key => triton {
      r133_z = tl.arange($(rows))
      r133_value = tl.where(((r133_z / $(1536)) % $(256)) < $(128), tl.load($(lhs) + ((((((r133_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(1536)) + (((r133_z / $(192)) % $(8)) * $(192)) + (r133_z % $(192))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((r133_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(1536)) + (((r133_z / $(192)) % $(8)) * $(192)) + (r133_z % $(192))), dtype=tl.bfloat16))
      r133_value = r133_value.to(tl.bfloat16)
      r133_value = tl.broadcast_to(r133_value, [$(rows)])
      tl.store($(dst) + r133_z, r133_value)
    }
  | .value => triton {
      r134_z = tl.arange($(rows))
      r134_value = tl.where(((r134_z / $(1024)) % $(256)) < $(128), tl.load($(lhs) + ((((((r134_z / $(1024)) % $(256)) - $(0)) % $(128)) * $(1024)) + (((r134_z / $(128)) % $(8)) * $(128)) + (r134_z % $(128))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((r134_z / $(1024)) % $(256)) - $(128)) % $(128)) * $(1024)) + (((r134_z / $(128)) % $(8)) * $(128)) + (r134_z % $(128))), dtype=tl.bfloat16))
      r134_value = r134_value.to(tl.bfloat16)
      r134_value = tl.broadcast_to(r134_value, [$(rows)])
      tl.store($(dst) + r134_z, r134_value)
    }

private abbrev limits := BufferBounds.bounds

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

def joined (stage : Stage) (lhs rhs : Nat → FP.Value .bf16) (i : Nat) : FP.Value .bf16 :=
  if (plan stage).test.offset i < (plan stage).threshold then lhs ((plan stage).leftIndex.offset i)
  else rhs ((plan stage).rightIndex.offset i)

private theorem word (stage : Stage) (rows : Nat) (s : State Word) (lhs rhs : Nat → FP.Value .bf16)
    (i : TileIndex [rows])
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun k => bf (lhs k)))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun k => bf (rhs k))) :
    (plan stage).words rows s i = store16 (joined stage lhs rhs i.1.val) := by
  unfold local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection.Plan.words joined
  split
  · rw [left _ (left_fit stage i.1.val)]
    rfl
  · rw [right _ (right_fit stage i.1.val)]
    rfl

private theorem written (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (ready : s.regs .nat [rows] (plan stage).register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] (plan stage).result = some words)
    (outWord : Nat → FP.Value .bf16) (read : ∀ i, words i = store16 (outWord i.1.val)) :
    MemoryAs (finish rest rows stage s ready words loaded).val (output stage) rows (fun i => bf (outWord i)) := by
  intro i live
  cases stage <;> simp only [finish, output]
  all_goals rw [dense_at rows _ _ _ i live, read]
  all_goals rfl

attribute [local irreducible] Kernels.candidate finish values in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word) (lhs rhs : Nat → FP.Value .bf16)
    (left : MemoryAs s (Region.cast (plan stage).leftSource) (leftSize stage) (fun i => bf (lhs i)))
    (right : MemoryAs s (Region.cast (plan stage).rightSource) (rightSize stage) (fun i => bf (rhs i))) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (output stage) (size stage) (fun i => bf (joined stage lhs rhs i)) := by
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
  have result : MemoryAs t.val (output stage) rows (fun i => bf (joined stage lhs rhs i)) := by
    apply written rest rows stage a ready words loaded (joined stage lhs rhs)
    intro i
    exact word stage rows seed lhs rhs i left right
  exact ⟨t.val, pin (pin (beginning.concat last) (partition rows stage)) (code_exact stage), result⟩

open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

def valueWord := joined .value SparseOverflowCandidateCast.narrowed (fun _ => plus16)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_9" 262144 (fun i => bf (valueWord i))

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits (CandidatePair.targetBody.take 687) s t ∧ Ready t := by
  obtain ⟨a, front, initial⟩ := SparseCandidateSecondAdjoint.candidate rest s input dy
  obtain ⟨b, query, q⟩ := execute rest .query a (fun _ => plus16) (fun _ => plus16) initial.earlier.query initial.later.query
  obtain ⟨c, key, k⟩ := execute rest .key b (fun _ => plus16) (fun _ => plus16)
    (keep query (by decide +kernel) initial.earlier.key) (keep query (by decide +kernel) initial.later.key)
  have first := query.concat key
  obtain ⟨t, value, v⟩ := execute rest .value c SparseOverflowCandidateCast.narrowed (fun _ => plus16)
    (keep first (by decide +kernel) initial.earlier.value) (keep first (by decide +kernel) initial.later.value)
  have throughQ := concatenate_prefix (body := CandidatePair.targetBody) (offset := 672) (count := 5) front query
  have throughK := concatenate_prefix (body := CandidatePair.targetBody) (offset := 677) (count := 5) throughQ key
  have qZero : MemoryAs b "candidate_vcat_7" 393216 (fun _ => bf plus16) := by
    simpa only [joined, ite_self] using q
  have kZero : MemoryAs c "candidate_vcat_8" 393216 (fun _ => bf plus16) := by
    simpa only [joined, ite_self] using k
  exact ⟨t, concatenate_prefix (body := CandidatePair.targetBody) (offset := 682) (count := 5) throughK value,
    ⟨keep (key.concat value) (by decide +kernel) qZero, keep value (by decide +kernel) kZero, v⟩⟩

theorem value_at_zero : valueWord 0 = VeriTile.Triton.FP.FA4MLA.positiveInf16 :=
  SparseOverflowCandidateCast.first_output

#axiomsClean candidate
#axiomsClean value_at_zero
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateJoined
