import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.IndexedSelection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.SelectionStage

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def axisStmt (p : Plan) (n : Nat) : ComputeStmt :=
  .assign .nat [n] p.register (.alg (.arange n))

def writeCode (p : Plan) (out : RegionName) (n : Nat) : List ComputeStmt :=
  (muon_register_template ["select_axis" => p.register, "select_value" => p.result]
    (triton {
      select_axis = tl.arange($(n))
      select_value = tl.load($(out) + select_axis, dtype=tl.bfloat16)
      select_value = select_value.to(tl.bfloat16)
      select_value = tl.broadcast_to(select_value, [$(n)])
      tl.store($(out) + select_axis, select_value)
    })).surfaceBody.drop 2

def code (p : Plan) (out : RegionName) (n : Nat) : List ComputeStmt :=
  [axisStmt p n, p.instruction n] ++ writeCode p out n

private def indices (p : Plan) (n : Nat) (s : State Word) : State Word :=
  s.setReg p.register .nat [n] (fun i => i.1.val)

private def result (p : Plan) (n : Nat) (s : State Word) : State Word :=
  (indices p n s).setReg p.result .bf16 [n] (p.words n (indices p n s))

private theorem ran_axis (M : Algebra Word) (p : Plan) (n : Nat) (s : State Word) :
    step M (axisStmt p n) s = some (indices p n s) := by
  simp [axisStmt, indices, step, evalExpr, evalOp_unfold]

private theorem axis_ready (p : Plan) (n : Nat) (s : State Word) :
    (indices p n s).regs .nat [n] p.register = some (fun i => i.1.val) := by
  simp [indices, State.setReg]

private theorem ran_front (M : Algebra Word) (b : RegionName → Nat) (p : Plan) (n : Nat)
    (s : State Word)
    (l : ∀ i, p.leftIndex.offset i < b (Region.cast p.leftSource))
    (r : ∀ i, p.rightIndex.offset i < b (Region.cast p.rightSource)) :
    Trace M b [axisStmt p n, p.instruction n] s (result p n s) := by
  have next := p.read M n (indices p n s) (axis_ready p n s)
  constructor
  · rw [run, ran_axis]
    change run M [p.instruction n] (indices p n s) = _
    rw [run, next]
    simp only [Option.bind_some, run, result] <;> rfl
  · apply Safety.traceSafeList_cons_of_step (t := indices p n s)
    · simp [axisStmt, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
    · exact ran_axis M p n s
    · apply Safety.traceSafeList_cons_of_step
      · exact p.safe M n (indices p n s) b (axis_ready p n s) l r
      · exact next
      · exact Safety.traceSafeList_nil _ _ _

private def finish (M : Algebra Word) (p : Plan) (out : RegionName) (n : Nat) (s : State Word)
    (castWord : ∀ w, M.cast none .bf16 .bf16 w = w) (different : p.register ≠ p.result)
    (ready : s.regs .nat [n] p.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [n]) (loaded : s.regs .bf16 [n] p.result = some words) :
    {t : State Word // run M (writeCode p out n) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [writeCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded, different, Ne.symm different, castWord]
  try rfl

private theorem finish_safe (M : Algebra Word) (b : RegionName → Nat) (p : Plan)
    (out : RegionName) (n : Nat) (s : State Word)
    (different : p.register ≠ p.result)
    (ready : s.regs .nat [n] p.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [n]) (loaded : s.regs .bf16 [n] p.result = some words)
    (fits : n ≤ b out) :
    Safety.traceSafeList M b (writeCode p out n) s := by
  simp [writeCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded,
    different, Ne.symm different, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le fits

private theorem readback (M : Algebra Word) (p : Plan) (out : RegionName) (n : Nat) (s : State Word)
    (castWord : ∀ w, M.cast none .bf16 .bf16 w = w) (different : p.register ≠ p.result)
    (ready : s.regs .nat [n] p.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [n]) (loaded : s.regs .bf16 [n] p.result = some words)
    (i : Fin n) :
    (finish M p out n s castWord different ready words loaded).val.mem out i.val =
      Cell.mk .bf16 (words (i, ())) := by
  simp only [finish]
  rw [dense_at n out _ _ _ i.isLt]

attribute [local irreducible] finish result in
theorem execute (M : Algebra Word) (b : RegionName → Nat) (p : Plan)
    (out : RegionName) (n : Nat) (s : State Word)
    (castWord : ∀ w, M.cast none .bf16 .bf16 w = w) (different : p.register ≠ p.result)
    (l : ∀ i, p.leftIndex.offset i < b (Region.cast p.leftSource))
    (r : ∀ i, p.rightIndex.offset i < b (Region.cast p.rightSource)) (fits : n ≤ b out) :
    ∃ t, Trace M b (code p out n) s t ∧ ∀ i : Fin n,
      t.mem out i.val = Cell.mk .bf16 (p.words n s (i, ())) := by
  let a := result p n s
  let words := p.words n (indices p n s)
  have regs : a.regs .nat [n] p.register = some (fun i => i.1.val) := by
    unfold a result indices
    simp [State.setReg, different, Ne.symm different]
  have values : a.regs .bf16 [n] p.result = some words := by
    unfold a result
    simp [State.setReg, words]
  let t := finish M p out n a castWord different regs words values
  have firstTrace := ran_front M b p n s l r
  have suffix : Trace M b (writeCode p out n) a t.val :=
    ⟨t.property, finish_safe M b p out n a different regs words values fits⟩
  refine ⟨t.val, firstTrace.concat suffix, fun i => ?_⟩
  exact readback M p out n a castWord different regs words values i

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.SelectionStage
