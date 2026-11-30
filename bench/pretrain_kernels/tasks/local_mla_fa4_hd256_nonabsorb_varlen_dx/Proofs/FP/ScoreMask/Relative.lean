import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreMask.Position

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreMask.Relative

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width offset)
open CandidateWideScore (area)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

def target : Segment → RegionName
  | .first => "candidate_vsub_6"
  | .middle => "candidate_vsub_7"
  | .last => "candidate_vsub_8"

private def register : Segment → String
  | .first => "r71"
  | .middle => "r82"
  | .last => "r93"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r71" then []
  else [("r71_z", stem ++ "_z"), (stem ++ "_z", "r71_z"),
        ("r71_value", stem ++ "_value"), (stem ++ "_value", "r71_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6 : RegionName := Position.target seg
  let candidate_vsub_6 : RegionName := target seg
  triton {
    r71_z = tl.arange($(rows))
    r71_value = (tl.load($(candidate_vadd_6) + r71_z, dtype=tl.int64) - tl.full([], $(width seg), dtype=tl.int64))
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(candidate_vsub_6) + r71_z, r71_value)
  }

abbrev chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 23)).take 4

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (target seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  have cap0 : limits (target seg) ≤ limits (Position.target seg) := by cases seg <;> decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro j
    have inside := j.isLt
    first
    | exact inside.trans_le fit
    | exact inside.trans_le (fit.trans cap0)

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : MemoryAs s (Position.target seg) (width seg) (fun i => signed ((i : Int) + (width seg : Int)))) :
    MemoryAs (evaluate rest seg (width seg) s).val (target seg) (width seg) (fun i => signed (i : Int)) := by
  intro i live
  simp only [evaluate]
  rw [dense_at (width seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [data i live, read_signed]
  change signed (((i : Int) + (width seg : Int)) - (width seg : Int)) = _
  rw [Int.add_sub_cancel]

attribute [local irreducible] evaluate relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : MemoryAs s (Position.target seg) (width seg) (fun i => signed ((i : Int) + (width seg : Int)))) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ MemoryAs t (target seg) (width seg) (fun i => signed (i : Int)) := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (width seg) seed
  have step := safe rest seg (width seg) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have dataAtSource := source_memory (names := map) rfl data
  have readback := words rest seg seed dataAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreMask.Relative
