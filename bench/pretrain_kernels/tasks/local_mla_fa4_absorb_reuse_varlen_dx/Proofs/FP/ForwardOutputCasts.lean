import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardOutputCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width start)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private abbrev input : RegionName := "candidate_vbmm_4"

def output : Segment → RegionName
  | .first => "candidate_vto_copy_41"
  | .middle => "candidate_vto_copy_49"
  | .last => "candidate_vto_copy_57"

private def register : Segment → RegName
  | .first => "r123"
  | .middle => "r149"
  | .last => "r175"

private def offset : Segment → Nat
  | .first => 666
  | .middle => 789
  | .last => 912

def size (seg : Segment) : Nat := width seg * 1024

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r123" then []
  else [("r123_z", stem ++ "_z"), (stem ++ "_z", "r123_z"),
        ("r123_value", stem ++ "_value"), (stem ++ "_value", "r123_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def slice (width : Nat) (rows : Nat) (input output : RegionName) (sourceStart : Nat) :
    ComputeKernel :=
  if sourceStart = 0 then triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.load($(input) + ((((r123_z / $(width * 128)) % $(8)) * $(16384)) +
      (((r123_z / $(128)) % $(width)) * $(128)) + (r123_z % $(128))), dtype=tl.bfloat16)
    r123_value = r123_value.to(tl.float32)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(output) + r123_z, r123_value)
  } else triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.load($(input) + ((((r123_z / $(width * 128)) % $(8)) * $(16384)) +
      (((r123_z / $(128)) % $(width)) * $(128)) + (r123_z % $(128)) + $(sourceStart * 128)),
      dtype=tl.bfloat16)
    r123_value = r123_value.to(tl.float32)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(output) + r123_z, r123_value)
  }

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  slice (width seg) rows input (output seg) (start seg)

abbrev chunk (seg : Segment) :=
  (Kernels.candidate.surfaceBody.drop (offset seg)).take 5

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (size seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    { t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t } := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, slice, width, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (output seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  have sourceFit : 131072 ≤ limits input := by decide +kernel
  cases seg
  all_goals
    simp [code, slice, width, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
    all_goals repeat' constructor
  all_goals
    intro i
    have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by omega) sourceFit

abbrev InputZero (s : State Word) :=
  MemoryAs s input 131072 (fun _ => bf plus16)

abbrev OutputZero (seg : Segment) (s : State Word) :=
  MemoryAs s (output seg) (size seg) (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : InputZero s) :
    OutputZero seg (evaluate rest seg (size seg) s).val := by
  intro i live
  cases seg
  all_goals
    simp only [evaluate]
    rw [dense_at _ _ _ _ i live]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
      ofFloat, toFloat, Fin.val_mk, canonical_fp32_load]
    rw [data _ (by omega), read_bf]
    exact congrArg fp (show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel)

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : InputZero s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ OutputZero seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let result := evaluate rest seg (size seg) seed
  have fit : size seg ≤ limits (output seg) := by cases seg <;> decide +kernel
  have caps : sourceBounds map limits = limits := rfl
  have out := words rest seg seed (source_memory (names := map) rfl data)
  exact ⟨relabel map result.val, (source seg).transfer_trace (backend rest) limits s result.val
    result.property (caps.symm ▸ safe rest seg (size seg) seed fit), target_memory (names := map) rfl out⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardOutputCasts
