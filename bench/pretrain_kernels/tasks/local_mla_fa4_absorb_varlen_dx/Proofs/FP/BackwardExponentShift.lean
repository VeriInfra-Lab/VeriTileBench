import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.SegmentRowWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.BackwardExponentShift

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width start)
open CandidateScoreWiden (backwardOffset)
open CandidateWideScore (area)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

def target : Segment → RegionName
  | .first => "candidate_vsub_13"
  | .middle => "candidate_vsub_16"
  | .last => "candidate_vsub_19"

private def register : Segment → String
  | .first => "r116"
  | .middle => "r142"
  | .last => "r168"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r116" then []
  else [("r116_z", stem ++ "_z"), (stem ++ "_z", "r116_z"),
        ("r116_value", stem ++ "_value"), (stem ++ "_value", "r116_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def mask : Segment → RegionName
  | .first => "candidate_vmasked_fill_6"
  | .middle => "candidate_vmasked_fill_7"
  | .last => "candidate_vmasked_fill_8"

abbrev Scores (seg : Segment) (s : State Word) :=
  MemoryAs s (mask seg) (8 * area seg)
    (fun i => fp (SegmentRowWords.logit (i / width seg % width seg) (i % width seg)))

def active (seg : Segment) (i : Nat) : Prop := i % width seg ≤ i / width seg % width seg

instance (seg : Segment) (i : Nat) : Decidable (active seg i) := by
  unfold active
  infer_instance

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let dst := target seg
  let mask := mask seg
  let saved : RegionName := "candidate_vcat_10"
  if start seg = 0 then triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(mask) + ((((r116_z / $(area seg)) % $(8)) * $(area seg)) + (((r116_z / $(width seg)) % $(width seg)) * $(width seg)) + (r116_z % $(width seg))), dtype=tl.float32) - tl.load($(saved) + ((((r116_z / $(width seg)) % $(width seg)) * $(8)) + ((r116_z / $(area seg)) % $(8))), dtype=tl.float32))
    r116_value = r116_value.to(tl.float32)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(dst) + r116_z, r116_value)
  } else triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(mask) + ((((r116_z / $(area seg)) % $(8)) * $(area seg)) + (((r116_z / $(width seg)) % $(width seg)) * $(width seg)) + (r116_z % $(width seg))), dtype=tl.float32) - tl.load($(saved) + ((((r116_z / $(width seg)) % $(width seg)) * $(8)) + ((r116_z / $(area seg)) % $(8)) + $(start seg * 8)), dtype=tl.float32))
    r116_value = r116_value.to(tl.float32)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(dst) + r116_z, r116_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 51)).take 5

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * area seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (target seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  have cap0 : 8 * area seg ≤ limits (mask seg) := by cases seg <;> decide +kernel
  have cap1 : 1024 ≤ limits ("candidate_vcat_10") := by cases seg <;> decide +kernel
  cases seg
  all_goals
    simp [code, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro j
    have inside := j.isLt
    first
    | exact inside.trans_le fit
    | exact Nat.lt_of_lt_of_le (by simp only [width, area, start] at *; omega) cap0
    | exact Nat.lt_of_lt_of_le (by simp only [width, area, start] at *; omega) cap1

abbrev Output (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * area seg) (fun i => fp (if active seg i then zero32 else negativeInfinity))

private theorem shift_word (seg : Segment) (i : Nat) :
    FP.sub .ieeeValue (SegmentRowWords.logit (i / width seg % width seg) (i % width seg))
      FP.NonAbsorbWideScore.scaledScore = (if active seg i then zero32 else negativeInfinity) := by
  unfold SegmentRowWords.logit active
  split <;> decide +kernel

abbrev SavedNormalizers (s : State Word) :=
  MemoryAs s "candidate_vcat_10" 1024 (fun _ => fp scaledScore)

private def scoreAddress (seg : Segment) (i : Nat) :=
  i / area seg % 8 * area seg + i / width seg % width seg * width seg + i % width seg

private def logAddress (seg : Segment) (i : Nat) :=
  i / width seg % width seg * 8 + i / area seg % 8 + start seg * 8

private theorem word_at (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (i : Nat) (within : i < rows) :
    (evaluate rest seg rows s).val.mem (target seg) i =
      fp (FP.sub .ieeeValue ((s.mem (mask seg) (scoreAddress seg i)).read .real).f32
        ((s.mem "candidate_vcat_10" (logAddress seg i)).read .real).f32) := by
  cases seg
  all_goals
    simp only [evaluate]
    rw [dense_at rows _ _ _ i within]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load, scoreAddress, logAddress, start, Nat.zero_mul, Nat.add_zero]
    rfl

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : Scores seg s) (logs : SavedNormalizers s) :
    Output seg (evaluate rest seg (8 * area seg) s).val := by
  intro i live
  have address : scoreAddress seg i = i := by
    cases seg <;> simp only [scoreAddress, width, area] at * <;> omega
  have bound : logAddress seg i < 1024 := by
    cases seg <;> simp only [logAddress, width, area, start] <;> omega
  rw [word_at rest seg _ s i live, address, data i live, logs _ bound]
  simp only [read_fp]
  exact congrArg fp (shift_word seg i)

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : Scores seg s) (logs : SavedNormalizers s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (8 * area seg) seed
  have step := safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have dataAtSource := source_memory (names := map) rfl data
  have logsAtSource := source_memory (names := map) rfl logs
  have readback := words rest seg seed dataAtSource logsAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean word_at
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.BackwardExponentShift
