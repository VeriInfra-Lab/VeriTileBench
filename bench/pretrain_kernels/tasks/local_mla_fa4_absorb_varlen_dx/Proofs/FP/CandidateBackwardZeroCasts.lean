import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardZeroCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width start)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Operand where
  | value
  | upstream
  | forwardOutput

abbrev offset := CandidateScoreWiden.backwardOffset

private def relative : Operand → Nat
  | .value => 10
  | .upstream => 15
  | .forwardOutput => 20

def input : Operand → RegionName
  | .value => "candidate_vbmm_6"
  | .upstream => "candidate_vmm_10"
  | .forwardOutput => "candidate_vcat_9"

def output : Segment → Operand → RegionName
  | .first, .value => "candidate_vto_copy_48"
  | .first, .upstream => "candidate_vto_copy_49"
  | .first, .forwardOutput => "candidate_vto_copy_50"
  | .middle, .value => "candidate_vto_copy_56"
  | .middle, .upstream => "candidate_vto_copy_57"
  | .middle, .forwardOutput => "candidate_vto_copy_58"
  | .last, .value => "candidate_vto_copy_64"
  | .last, .upstream => "candidate_vto_copy_65"
  | .last, .forwardOutput => "candidate_vto_copy_66"

def size (seg : Segment) : Nat := width seg * 1024

private def register : Segment → Operand → String
  | .first, .value => "r107"
  | .first, .upstream => "r108"
  | .first, .forwardOutput => "r109"
  | .middle, .value => "r133"
  | .middle, .upstream => "r134"
  | .middle, .forwardOutput => "r135"
  | .last, .value => "r159"
  | .last, .upstream => "r160"
  | .last, .forwardOutput => "r161"

private abbrev limits := BufferBounds.bounds

private def swaps (seg : Segment) (op : Operand) : List (RegName × RegName) :=
  let stem := register seg op
  if stem = "r107" then []
  else [("r107_z", stem ++ "_z"), (stem ++ "_z", "r107_z"),
        ("r107_value", stem ++ "_value"), (stem ++ "_value", "r107_value")]

private def names (seg : Segment) (op : Operand) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg op)
      (by cases seg <;> cases op <;> decide +kernel)
      (by cases seg <;> cases op <;> decide +kernel)
      (by cases seg <;> cases op <;> decide +kernel)
      (by cases seg <;> cases op <;> decide +kernel), Equiv.refl _⟩

private def slice (width : Nat) (rows : Nat) (input output : RegionName) (sourceStart : Nat) :
    ComputeKernel :=
  if sourceStart = 0 then triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.load($(input) + ((((r107_z / $(128)) % $(width)) * $(1024)) +
      (((r107_z / $(width * 128)) % $(8)) * $(128)) + (r107_z % $(128))), dtype=tl.bfloat16)
    r107_value = r107_value.to(tl.float32)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(output) + r107_z, r107_value)
  } else triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.load($(input) + ((((r107_z / $(128)) % $(width)) * $(1024)) +
      (((r107_z / $(width * 128)) % $(8)) * $(128)) + (r107_z % $(128)) + $(sourceStart * 1024)),
      dtype=tl.bfloat16)
    r107_value = r107_value.to(tl.float32)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(output) + r107_z, r107_value)
  }

private def code (seg : Segment) (op : Operand) (rows : Nat) : ComputeKernel :=
  slice (width seg) rows (input op) (output seg op) (start seg)

abbrev chunk (seg : Segment) (op : Operand) :=
  (Kernels.candidate.surfaceBody.drop (offset seg + relative op)).take 5

private theorem source (seg : Segment) (op : Operand) :
    ProgramCorrespondence (names seg op) (code seg op (size seg)).surfaceBody (chunk seg op) := by
  cases seg <;> cases op <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (op : Operand) (rows : Nat) (s : State Word) :
    { t : State Word // run (backend rest) (code seg op rows).surfaceBody s = some t } := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, slice, width, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (op : Operand) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (output seg op)) :
    Safety.traceSafeList (backend rest) limits (code seg op rows).surfaceBody s := by
  have sourceFit : 131072 ≤ limits (input op) := by cases op <;> decide +kernel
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

abbrev InputZero (op : Operand) (s : State Word) :=
  MemoryAs s (input op) 131072 (fun _ => bf plus16)

abbrev OutputZero (seg : Segment) (op : Operand) (s : State Word) :=
  MemoryAs s (output seg op) (size seg) (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (seg : Segment) (op : Operand) (s : State Word)
    (data : InputZero op s) :
    OutputZero seg op (evaluate rest seg op (size seg) s).val := by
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
theorem execute (rest : Algebra Word) (seg : Segment) (op : Operand) (s : State Word)
    (data : InputZero op s) :
    ∃ t, Trace (backend rest) limits (chunk seg op) s t ∧ OutputZero seg op t := by
  let map := names seg op
  let seed := relabel map.symm s
  let result := evaluate rest seg op (size seg) seed
  have fit : size seg ≤ limits (output seg op) := by cases seg <;> cases op <;> decide +kernel
  have caps : sourceBounds map limits = limits := rfl
  have out := words rest seg op seed (source_memory (names := map) rfl data)
  exact ⟨relabel map result.val, (source seg op).transfer_trace (backend rest) limits s result.val
    result.property (caps.symm ▸ safe rest seg op (size seg) seed fit), target_memory (names := map) rfl out⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardZeroCasts
