import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BackwardExponentShift

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.BackwardExponentExponent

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
  | .first => "candidate_vexp"
  | .middle => "candidate_vexp_1"
  | .last => "candidate_vexp_2"

private def register : Segment → String
  | .first => "r117"
  | .middle => "r143"
  | .last => "r169"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r117" then []
  else [("r117_z", stem ++ "_z"), (stem ++ "_z", "r117_z"),
        ("r117_value", stem ++ "_value"), (stem ++ "_value", "r117_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let dst := target seg
  let src := BackwardExponentShift.target seg
  triton {
    r117_z = tl.arange($(rows))
    r117_value = tl.exp(tl.load($(src) + ((((r117_z / $(area seg)) % $(8)) * $(area seg)) + (((r117_z / $(width seg)) % $(width seg)) * $(width seg)) + (r117_z % $(width seg))), dtype=tl.float32))
    r117_value = r117_value.to(tl.float32)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(dst) + r117_z, r117_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 56)).take 5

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
  have cap0 : 8 * area seg ≤ limits (BackwardExponentShift.target seg) := by cases seg <;> decide +kernel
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
  MemoryAs s (target seg) (8 * area seg)
    (fun i => fp (if BackwardExponentShift.active seg i then one32 else zero32))

private def address (seg : Segment) (i : Nat) :=
  i / area seg % 8 * area seg + i / width seg % width seg * width seg + i % width seg

private theorem word_at (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (i : Nat) (within : i < rows) :
    (evaluate rest seg rows s).val.mem (target seg) i =
      Cell.mk .real ((backend rest).unary (some .fp32) .exp
        ((s.mem (BackwardExponentShift.target seg) (address seg i)).read .real)) := by
  simp only [evaluate]
  rw [dense_at rows (target seg) _ _ i within]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, address]
  rfl

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : BackwardExponentShift.Output seg s) :
    Output seg (evaluate rest seg (8 * area seg) s).val := by
  intro i live
  have field : address seg i = i := by cases seg <;> simp only [address, area, width] at * <;> omega
  rw [word_at rest seg _ s i live, field, data i live, read_fp]
  by_cases active : BackwardExponentShift.active seg i
  · simp only [if_pos active]
    exact congrArg (Cell.mk .real) ((exact_exps (profile (withSincos rest)) (some .fp32)).1)
  · simp only [if_neg active]
    exact congrArg (Cell.mk .real) ((exact_exps (profile (withSincos rest)) (some .fp32)).2.1)

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : BackwardExponentShift.Output seg s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (8 * area seg) seed
  have step := safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have dataAtSource := source_memory (names := map) rfl data
  have readback := words rest seg seed dataAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean word_at
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.BackwardExponentExponent
