import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.IndexedSelection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightPack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Index Plan)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev offset : Nat := 662
private abbrev size : Nat := 1048576
private abbrev leftSize : Nat := 524288
private abbrev rightSize : Nat := 524288
private abbrev output : RegionName := "candidate_vcat_10"

private def headCol := Index.map .lane (.remainder (.quotient .lane 512) 256)
private def page := Index.map .lane (.remainder (.quotient .lane 131072) 8)
private def col := Index.map .lane (.remainder .lane 512)
private def scaled (a : Index) (stride : Nat) := a.map (.times .lane stride)
private def reduced (a : Index) (modulus : Nat) := a.map (.remainder .lane modulus)

private def packedIndex (base : Nat) : Index :=
  let c := headCol.sub base
  let flat := ((scaled page 65536).add (scaled c 512)).add col
  let group := flat.map (.times (.remainder (.quotient .lane 65536) 8) 65536)
  let row := scaled (reduced ((scaled page 128).add c) 128) 512
  (group.add row).add col

private def plan : Plan :=
  ⟨"r130_z", "r130_value", headCol, 128, ⟨"candidate_vbmm_22"⟩, packedIndex 0,
    ⟨"candidate_vbmm_23"⟩, packedIndex 128⟩

private theorem packed_fit (base i : Nat) : (packedIndex base).offset i < 524288 := by
  let group := i / 131072 % 8
  let row := i / 512 % 256 - base
  have fit (a b c : Nat) : a % 8 * 65536 + b % 128 * 512 + c % 512 < 524288 := by omega
  exact fit ((group * 65536 + row * 512 + i % 512) / 65536) (group * 128 + row) i

private theorem picked (rows : Nat) (s : State Word) (i : Nat) (live : i < rows)
    (branch : ¬ plan.test.offset i < plan.threshold) (addr : plan.rightIndex.offset i = 0)
    (word : FP.Value .bf16) (right : s.mem "candidate_vbmm_23" 0 = bf word) :
    plan.words rows s (⟨i, live⟩, PUnit.unit) = store16 word := by
  unfold Plan.words
  simp only [Fin.val_mk, if_neg branch, addr]
  change (s.mem "candidate_vbmm_23" 0).read .bf16 = _
  rw [right, read_bf]

private def code (rows : Nat) : ComputeKernel :=
  let lhs := Region.cast plan.leftSource
  let rhs := Region.cast plan.rightSource
  let dst := output
  triton {
    r130_z = tl.arange($(rows))
    r130_value = tl.where(((r130_z / $(512)) % $(256)) < $(128), tl.load($(lhs) + ((((((((r130_z / $(131072)) % $(8)) * $(65536)) + ((((r130_z / $(512)) % $(256)) - $(0)) * $(512)) + (r130_z % $(512))) / $(65536)) % $(8)) * $(65536)) + ((((((r130_z / $(131072)) % $(8)) * $(128)) + (((r130_z / $(512)) % $(256)) - $(0))) % $(128)) * $(512)) + (r130_z % $(512))), dtype=tl.bfloat16), tl.load($(rhs) + ((((((((r130_z / $(131072)) % $(8)) * $(65536)) + ((((r130_z / $(512)) % $(256)) - $(128)) * $(512)) + (r130_z % $(512))) / $(65536)) % $(8)) * $(65536)) + ((((((r130_z / $(131072)) % $(8)) * $(128)) + (((r130_z / $(512)) % $(256)) - $(128))) % $(128)) * $(512)) + (r130_z % $(512))), dtype=tl.bfloat16))
    r130_value = r130_value.to(tl.bfloat16)
    r130_value = tl.broadcast_to(r130_value, [$(rows)])
    tl.store($(dst) + r130_z, r130_value)
  }

private abbrev limits := BufferBounds.bounds

private def axisInstruction (rows : Nat) : ComputeStmt :=
  .assign .nat [rows] plan.register (.alg (.arange rows))

private def initialCode (rows : Nat) : List ComputeStmt :=
  [axisInstruction rows, plan.instruction rows]

private def writeCode (rows : Nat) : List ComputeStmt := (code rows).surfaceBody.drop 2

private theorem partition (rows : Nat) :
    initialCode rows ++ writeCode rows = (code rows).surfaceBody := rfl

private theorem code_exact :
    (code size).surfaceBody = (Kernels.candidate.surfaceBody.drop offset).take 5 := rfl

private def indices (rows : Nat) (s : State Word) :=
  s.setReg plan.register .nat [rows] (fun i => i.1.val)

private def values (rows : Nat) (s : State Word) :=
  (indices rows s).setReg plan.result .bf16 [rows] (plan.words rows (indices rows s))

private theorem ran_axis (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (axisInstruction rows) s = some (indices rows s) := by
  simp [axisInstruction, indices, step, evalExpr, evalOp_unfold]

private theorem axis_ready (rows : Nat) (s : State Word) :
    (indices rows s).regs .nat [rows] plan.register = some (fun i => i.1.val) := by
  simp [indices, State.setReg]

private theorem ran_read (M : Algebra Word) (rows : Nat) (s : State Word) :
    step M (plan.instruction rows) (indices rows s) = some (values rows s) :=
  plan.read M rows (indices rows s) (axis_ready rows s)

private theorem ran_start (M : Algebra Word) (rows : Nat) (s : State Word)
    (first : leftSize ≤ limits (Region.cast plan.leftSource))
    (second : rightSize ≤ limits (Region.cast plan.rightSource)) :
    Trace M limits (initialCode rows) s (values rows s) := by
  constructor
  · rw [initialCode, run, ran_axis]
    change run M [plan.instruction rows] (indices rows s) = _
    rw [run, ran_read]
    change run M [] (values rows s) = _
    rw [run]
  · unfold initialCode
    apply Safety.traceSafeList_cons_of_step (t := indices rows s)
    · simp [axisInstruction, Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
    · exact ran_axis M rows s
    · apply Safety.traceSafeList_cons_of_step (t := values rows s)
      · exact plan.safe M rows (indices rows s) limits (axis_ready rows s)
          (fun i => (packed_fit 0 i).trans_le first) (fun i => (packed_fit 128 i).trans_le second)
      · exact ran_read M rows s
      · exact Safety.traceSafeList_nil _ _ _

private def finish (rest : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] plan.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] plan.result = some words) :
    {t : State Word // run (backend rest) (writeCode rows) s = some t} := by
  simp only [plan] at ready loaded
  refine ⟨?_, ?_⟩
  swap
  simp [writeCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded]
  try rfl

private theorem finish_safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] plan.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] plan.result = some words)
    (fit : rows ≤ limits output) :
    Safety.traceSafeList (backend rest) limits (writeCode rows) s := by
  simp only [plan, output] at ready loaded fit
  simp [writeCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, TileShape.axisDim, ofFloat, toFloat, ready, loaded,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le fit

private theorem written (rest : Algebra Word) (rows : Nat) (s : State Word)
    (ready : s.regs .nat [rows] plan.register = some (fun i => i.1.val))
    (words : Values Word .bf16 [rows]) (loaded : s.regs .bf16 [rows] plan.result = some words)
    (i : Nat) (live : i < rows) (word : FP.Value .bf16)
    (seen : words (⟨i, live⟩, PUnit.unit) = store16 word) :
    (finish rest rows s ready words loaded).val.mem output i = bf word := by
  simp only [finish, output]
  rw [dense_at rows _ _ _ i live, seen]
  rfl

attribute [local irreducible] finish values in
private theorem executeAt (rest : Algebra Word) (s : State Word) (rows i : Nat) (live : i < rows)
    (fit : rows ≤ limits output) (branch : ¬ plan.test.offset i < plan.threshold)
    (addr : plan.rightIndex.offset i = 0) (word : FP.Value .bf16)
    (right : s.mem "candidate_vbmm_23" 0 = bf word) :
    ∃ t, Trace (backend rest) limits (code rows).surfaceBody s t ∧ t.mem output i = bf word := by
  let seed := indices rows s
  let a := values rows s
  let words := plan.words rows seed
  have distinct : plan.register ≠ plan.result := by
    decide +kernel
  have ready : a.regs .nat [rows] plan.register = some (fun i => i.1.val) := by
    unfold a values indices
    simp [State.setReg, distinct]
  have loaded : a.regs .bf16 [rows] plan.result = some words := by
    unfold a values
    simp [State.setReg, words, seed]
  let t := finish rest rows a ready words loaded
  have beginning : Trace (backend rest) limits (initialCode rows) s a :=
    ran_start (backend rest) rows s (by decide +kernel) (by decide +kernel)
  have last : Trace (backend rest) limits (writeCode rows) a t.val :=
    ⟨t.property, finish_safe rest rows a ready words loaded fit⟩
  have result : t.val.mem output i = bf word := by
    exact written rest rows a ready words loaded i live word
      (picked rows seed i live branch addr word (show seed.mem "candidate_vbmm_23" 0 = bf word from right))
  exact ⟨t.val, pin (beginning.concat last) (partition rows), result⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (word : FP.Value .bf16)
    (right : s.mem "candidate_vbmm_23" 0 = bf word) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop offset).take 5) s t ∧
      t.mem output 65536 = bf word := by
  obtain ⟨t, ran, observed⟩ := executeAt rest s size 65536 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) word right
  exact ⟨t, pin ran code_exact, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightPack
