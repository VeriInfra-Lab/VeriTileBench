import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientPoint.ScaleQuery

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width)
open CandidateScoreWiden (backwardOffset)
open CandidateWideScore (area)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

def target : Segment → RegionName
  | .first => "candidate_vmul_30"
  | .middle => "candidate_vmul_35"
  | .last => "candidate_vmul_40"

private def register : Segment → String
  | .first => "r124"
  | .middle => "r150"
  | .last => "r176"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r124" then []
  else [("r124_z", stem ++ "_z"), (stem ++ "_z", "r124_z"),
        ("r124_value", stem ++ "_value"), (stem ++ "_value", "r124_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def left : Segment → RegionName
  | .first => "candidate_vbmm_15"
  | .middle => "candidate_vbmm_20"
  | .last => "candidate_vbmm_25"
private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let leftPtr := left seg
  let targetPtr := target seg
  triton {
    r124_z = tl.arange($(rows))
    r124_value = (tl.load($(leftPtr) + ((((r124_z / $(width seg * 192)) % $(8)) * $(width seg * 192)) + (((r124_z / $(192)) % $(width seg)) * $(192)) + (r124_z % $(192))), dtype=tl.float32) * 0.07216878364870322)
    r124_value = r124_value.to(tl.float32)
    r124_value = tl.broadcast_to(r124_value, [$(rows)])
    tl.store($(targetPtr) + r124_z, r124_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 90)).take 5

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * (width seg * 192))).surfaceBody (chunk seg) := by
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
  have cap0 : 8 * (width seg * 192) ≤ limits (left seg) := by cases seg <;> decide +kernel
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

abbrev Output (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * (width seg * 192)) (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (x : MemoryAs s (left seg) (8 * (width seg * 192)) (fun _ => fp zero32)) :
    Output seg (evaluate rest seg (8 * (width seg * 192)) s).val := by
  intro i live
  simp only [evaluate]
  rw [dense_at (8 * (width seg * 192)) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [x _ (by cases seg <;> simp only [width, area] at * <;> omega), read_fp,
    (mapped_literals (primitive rest) _).2.2.2.2.2.2.2.1]
  exact congrArg fp GradientZeroWords.scaled

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (x : MemoryAs s (left seg) (8 * (width seg * 192)) (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (8 * (width seg * 192)) seed
  have step := safe rest seg (8 * (width seg * 192)) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have dataAtSource := source_memory (names := map) rfl x
  have readback := words rest seg seed dataAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientPoint.ScaleQuery
