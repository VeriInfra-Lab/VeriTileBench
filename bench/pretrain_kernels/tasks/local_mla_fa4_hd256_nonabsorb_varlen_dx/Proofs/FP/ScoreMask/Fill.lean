import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateProbabilityWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.SegmentRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreMask.Scale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreMask.Predicate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreMask.Fill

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
  | .first => "candidate_vmasked_fill"
  | .middle => "candidate_vmasked_fill_1"
  | .last => "candidate_vmasked_fill_2"

private def register : Segment → String
  | .first => "r73"
  | .middle => "r84"
  | .last => "r95"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r73" then []
  else [("r73_z", stem ++ "_z"), (stem ++ "_z", "r73_z"),
        ("r73_value", stem ++ "_value"), (stem ++ "_value", "r73_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let candidate_vgt : RegionName := Predicate.target seg
  let candidate_vmul_21 : RegionName := Scale.target seg
  let candidate_vmasked_fill : RegionName := target seg
  triton {
    r73_z = tl.arange($(rows))
    r73_value = tl.where(tl.load($(candidate_vgt) + ((((r73_z / $(width seg)) % $(width seg)) * $(width seg)) + (r73_z % $(width seg))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_21) + ((((r73_z / $(area seg)) % $(8)) * $(area seg)) + (((r73_z / $(width seg)) % $(width seg)) * $(width seg)) + (r73_z % $(width seg))), dtype=tl.float32))
    r73_value = r73_value.to(tl.float32)
    r73_value = tl.broadcast_to(r73_value, [$(rows)])
    tl.store($(candidate_vmasked_fill) + r73_z, r73_value)
  }

abbrev chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 31)).take 5

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * area seg)).surfaceBody (chunk seg) := by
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
  have cap0 : area seg ≤ limits (Predicate.target seg) := by cases seg <;> decide +kernel
  have cap1 : 8 * area seg ≤ limits (Scale.target seg) := by cases seg <;> decide +kernel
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
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) cap1

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (flags : MemoryAs s (Predicate.target seg) (area seg) (fun i => predicate (Predicate.off seg i)))
    (data : MemoryAs s (Scale.target seg) (8 * area seg) (fun _ => fp local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilityWords.scaledScore)) :
    MemoryAs (evaluate rest seg (8 * area seg) s).val (target seg) (8 * area seg) (fun i => fp (SegmentRowWords.logit (i / width seg % width seg) (i % width seg))) := by
  intro i live
  simp only [evaluate]
  rw [dense_at (8 * area seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  let maskIndex := i / width seg % width seg * width seg + i % width seg
  have indexFits : maskIndex < area seg := by cases seg <;> dsimp [maskIndex, width, area] <;> omega
  have line : maskIndex / width seg % width seg = i / width seg % width seg := by
    cases seg <;> dsimp [maskIndex, width] <;> omega
  have column : maskIndex % width seg = i % width seg := by
    cases seg <;> dsimp [maskIndex, width] <;> omega
  have observed := flags maskIndex indexFits
  have read : i / area seg % 8 * area seg + i / width seg % width seg * width seg +
      i % width seg = i := by
    cases seg <;> simp only [area, width] at * <;> omega
  rw [observed, read_predicate, read, data i live, read_fp]
  unfold Predicate.off SegmentRowWords.logit
  rw [line, column]
  by_cases h : i % width seg ≤ i / width seg % width seg
  · have nonmask : ¬ ((i / width seg % width seg : Nat) : Int) < ((i % width seg : Nat) : Int) := by omega
    simp only [if_pos h, decide_eq_false nonmask, Bool.false_eq_true, if_false]
    rfl
  · have masked : ((i / width seg % width seg : Nat) : Int) < ((i % width seg : Nat) : Int) := by omega
    simp only [if_neg h, decide_eq_true masked, if_true]
    rfl

attribute [local irreducible] evaluate relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (flags : MemoryAs s (Predicate.target seg) (area seg) (fun i => predicate (Predicate.off seg i)))
    (data : MemoryAs s (Scale.target seg) (8 * area seg) (fun _ => fp local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilityWords.scaledScore)) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ MemoryAs t (target seg) (8 * area seg) (fun i => fp (SegmentRowWords.logit (i / width seg % width seg) (i % width seg))) := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (8 * area seg) seed
  have step := safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have flagsAtSource := source_memory (names := map) rfl flags
  have dataAtSource := source_memory (names := map) rfl data
  have readback := words rest seg seed flagsAtSource dataAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreMask.Fill
