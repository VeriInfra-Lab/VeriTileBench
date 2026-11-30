import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BackwardExponentExponent

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientPoint.ProbabilityProduct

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
  | .first => "candidate_vmul_29"
  | .middle => "candidate_vmul_34"
  | .last => "candidate_vmul_39"

private def register : Segment → String
  | .first => "r122"
  | .middle => "r148"
  | .last => "r174"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r122" then []
  else [("r122_z", stem ++ "_z"), (stem ++ "_z", "r122_z"),
        ("r122_value", stem ++ "_value"), (stem ++ "_value", "r122_value")]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

def left : Segment → RegionName
  | .first => "candidate_vexp"
  | .middle => "candidate_vexp_1"
  | .last => "candidate_vexp_2"

def right : Segment → RegionName
  | .first => "candidate_vsub_14"
  | .middle => "candidate_vsub_17"
  | .last => "candidate_vsub_20"
private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let leftPtr := left seg
  let rightPtr := right seg
  let targetPtr := target seg
  triton {
    r122_z = tl.arange($(rows))
    r122_value = (tl.load($(leftPtr) + ((((r122_z / $(area seg)) % $(8)) * $(area seg)) + (((r122_z / $(width seg)) % $(width seg)) * $(width seg)) + (r122_z % $(width seg))), dtype=tl.float32) * tl.load($(rightPtr) + ((((r122_z / $(area seg)) % $(8)) * $(area seg)) + (((r122_z / $(width seg)) % $(width seg)) * $(width seg)) + (r122_z % $(width seg))), dtype=tl.float32))
    r122_value = r122_value.to(tl.float32)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(targetPtr) + r122_z, r122_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 81)).take 5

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
  have cap0 : 8 * area seg ≤ limits (left seg) := by cases seg <;> decide +kernel
  have cap1 : 8 * area seg ≤ limits (right seg) := by cases seg <;> decide +kernel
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

abbrev Output (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * area seg) (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (x : BackwardExponentExponent.Output seg s)
    (y : MemoryAs s (right seg) (8 * area seg) (fun _ => fp zero32)) :
    Output seg (evaluate rest seg (8 * area seg) s).val := by
  intro i live
  simp only [evaluate]
  rw [dense_at (8 * area seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  let j := i / area seg % 8 * area seg + i / width seg % width seg * width seg + i % width seg
  have bound : j < 8 * area seg := by cases seg <;> dsimp [j, area, width] <;> omega
  have sourcePort : left seg = BackwardExponentExponent.target seg := by cases seg <;> rfl
  have p := x j bound
  change s.mem (BackwardExponentExponent.target seg) j = _ at p
  rw [← sourcePort] at p
  rw [p, y j bound]
  simp only [read_fp]
  by_cases active : BackwardExponentShift.active seg j
  · simp only [if_pos active]
    exact congrArg fp (GradientZeroWords.probability_times_zero Bool.true)
  · simp only [if_neg active]
    exact congrArg fp GradientZeroWords.mul

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (x : BackwardExponentExponent.Output seg s)
    (y : MemoryAs s (right seg) (8 * area seg) (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let ran := evaluate rest seg (8 * area seg) seed
  have step := safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)
  have caps : sourceBounds map limits = limits := rfl
  have dataAtSource := source_memory (names := map) rfl x
  have yAtSource := source_memory (names := map) rfl y
  have readback := words rest seg seed dataAtSource yAtSource
  exact ⟨relabel map ran.val, (source seg).transfer_trace (backend rest) limits s ran.val ran.property
    (caps.symm ▸ step), target_memory (names := map) rfl readback⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientPoint.ProbabilityProduct
