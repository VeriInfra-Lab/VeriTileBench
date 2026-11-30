import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAbsorbedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero widen)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery (outputWord)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width start)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Operand where
  | rotaryQuery
  | rotaryKey
  | latentQuery
  | latentKey

def lanes : Operand → Nat
  | .rotaryQuery | .rotaryKey => 64
  | .latentQuery | .latentKey => 512

def heads : Operand → Nat
  | .rotaryQuery | .latentQuery => 8
  | .rotaryKey | .latentKey => 1

def origin : Operand → RegionName
  | .rotaryQuery => "candidate_vcat_4"
  | .rotaryKey => "candidate_vcat_5"
  | .latentQuery => "candidate_vbmm"
  | .latentKey => "candidate_vto_copy_21"

def target : Segment → Operand → RegionName
  | .first, .rotaryQuery => "candidate_vto_copy_22"
  | .first, .rotaryKey => "candidate_vto_copy_23"
  | .first, .latentQuery => "candidate_vto_copy_24"
  | .first, .latentKey => "candidate_vto_copy_25"
  | .middle, .rotaryQuery => "candidate_vto_copy_27"
  | .middle, .rotaryKey => "candidate_vto_copy_28"
  | .middle, .latentQuery => "candidate_vto_copy_29"
  | .middle, .latentKey => "candidate_vto_copy_30"
  | .last, .rotaryQuery => "candidate_vto_copy_32"
  | .last, .rotaryKey => "candidate_vto_copy_33"
  | .last, .latentQuery => "candidate_vto_copy_34"
  | .last, .latentKey => "candidate_vto_copy_35"

def sourceOffset : Segment → Operand → Nat
  | .first, .rotaryQuery => 324
  | .first, .rotaryKey => 329
  | .first, .latentQuery => 338
  | .first, .latentKey => 343
  | .middle, .rotaryQuery => 418
  | .middle, .rotaryKey => 423
  | .middle, .latentQuery => 432
  | .middle, .latentKey => 437
  | .last, .rotaryQuery => 512
  | .last, .rotaryKey => 517
  | .last, .latentQuery => 526
  | .last, .latentKey => 531

private def stem : Segment → Operand → String
  | .first, .rotaryQuery => "r63"
  | .first, .rotaryKey => "r64"
  | .first, .latentQuery => "r66"
  | .first, .latentKey => "r67"
  | .middle, .rotaryQuery => "r79"
  | .middle, .rotaryKey => "r80"
  | .middle, .latentQuery => "r82"
  | .middle, .latentKey => "r83"
  | .last, .rotaryQuery => "r95"
  | .last, .rotaryKey => "r96"
  | .last, .latentQuery => "r98"
  | .last, .latentKey => "r99"

private def renameEntries (seg : Segment) (kind : Operand) : List (RegName × RegName) :=
  let name := stem seg kind
  if name = "r63" then []
  else ["_z", "_value"].flatMap fun suffix =>
    [("r63" ++ suffix, name ++ suffix), (name ++ suffix, "r63" ++ suffix)]

private def names (seg : Segment) (kind : Operand) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (renameEntries seg kind)
    (by cases seg <;> cases kind <;> decide +kernel)
    (by cases seg <;> cases kind <;> decide +kernel)
    (by cases seg <;> cases kind <;> decide +kernel)
    (by cases seg <;> cases kind <;> decide +kernel), Equiv.refl _⟩

def size (seg : Segment) (kind : Operand) := heads kind * width seg * lanes kind

def capacity (kind : Operand) := heads kind * 128 * lanes kind

private def code (seg : Segment) (kind : Operand) (rows : Nat) : ComputeKernel :=
  let span := width seg
  let lanes := lanes kind
  let block := span * lanes
  let pitch := 128 * lanes
  let shift := start seg * lanes
  let input := origin kind
  let output := target seg kind
  if heads kind = 8 then
    if start seg = 0 then triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(input) + ((((r63_z / $(block)) % $(8)) * $(pitch)) + (((r63_z / $(lanes)) % $(span)) * $(lanes)) + (r63_z % $(lanes))), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(output) + r63_z, r63_value)
  }
    else triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(input) + ((((r63_z / $(block)) % $(8)) * $(pitch)) + (((r63_z / $(lanes)) % $(span)) * $(lanes)) + (r63_z % $(lanes)) + $(shift)), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(output) + r63_z, r63_value)
  }
  else
    if start seg = 0 then triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(input) + ((((r63_z / $(lanes)) % $(span)) * $(lanes)) + (r63_z % $(lanes))), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(output) + r63_z, r63_value)
  }
    else triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(input) + ((((r63_z / $(lanes)) % $(span)) * $(lanes)) + (r63_z % $(lanes)) + $(shift)), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(output) + r63_z, r63_value)
  }

abbrev chunk (seg : Segment) (kind : Operand) :=
  (Kernels.candidate.surfaceBody.drop (sourceOffset seg kind)).take 5

private theorem source (seg : Segment) (kind : Operand) :
    ProgramCorrespondence (names seg kind) (code seg kind (size seg kind)).surfaceBody (chunk seg kind) := by
  cases seg <;> cases kind <;> prove_gradient_correspondence

private abbrev limits := BufferBounds.bounds

private def evaluate (rest : Algebra Word) (seg : Segment) (kind : Operand) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg kind rows).surfaceBody s = some t} := by
  cases seg <;> cases kind
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, heads, lanes, width, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
      evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (kind : Operand) (rows : Nat) (s : State Word)
    (out : rows ≤ limits (target seg kind)) (input : capacity kind ≤ limits (origin kind)) :
    Safety.traceSafeList (backend rest) limits (code seg kind rows).surfaceBody s := by
  cases seg <;> cases kind
  all_goals
    simp [code, heads, lanes, width, start, capacity, ComputeKernel.surfaceBody, run, step, evalExpr,
      evalComputeOp, evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt,
      bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    have active := i.isLt
    first
    | exact active.trans_le out
    | apply Nat.lt_of_lt_of_le _ input
      simp only [capacity, heads, lanes]
      omega

abbrev InputValue (kind : Operand) (i : Nat) (v : FP.Value .bf16) : Prop :=
  match kind with
  | .rotaryQuery | .rotaryKey => IsZero v
  | .latentQuery => bf v = outputWord i
  | .latentKey => v = keyLatent

abbrev OutputValue (kind : Operand) (i : Nat) (v : FP.Value .fp32) : Prop :=
  match kind with
  | .rotaryQuery | .rotaryKey => IsZero v
  | .latentQuery => v = ForwardScoreWords.queryWord (decide (i % 512 = 0))
  | .latentKey => v = ForwardScoreWords.keyWord

def Input (kind : Operand) (s : State Word) : Prop :=
  ∀ i, i < capacity kind → ∃ v, s.mem (origin kind) i = bf v ∧ InputValue kind i v

def Packed (seg : Segment) (kind : Operand) (s : State Word) : Prop :=
  ∀ i, i < size seg kind → ∃ v, s.mem (target seg kind) i = fp v ∧ OutputValue kind i v

private def sourceAddress (seg : Segment) (kind : Operand) (i : Nat) : Nat :=
  let k := lanes kind
  let w := width seg
  let group := if heads kind = 8 then i / (w * k) % 8 * (128 * k) else 0
  group + i / k % w * k + i % k + start seg * k

private theorem words (rest : Algebra Word) (seg : Segment) (kind : Operand) (rows : Nat)
    (s : State Word) (fit : size seg kind ≤ rows) (data : Input kind s) :
    Packed seg kind (evaluate rest seg kind rows s).val := by
  intro i live
  let index := sourceAddress seg kind i
  have valid : index < capacity kind := by
    cases seg <;> cases kind <;> dsimp [index, sourceAddress, capacity, width, start, heads, lanes] <;> omega
  obtain ⟨v, cell, word⟩ := data index valid
  refine ⟨FP.cast .fp32 .ieeeValue v, ?_, ?_⟩
  · cases seg <;> cases kind
    all_goals
      simp only [evaluate]
      rw [dense_at rows _ _ _ i (live.trans_le fit)]
      simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
        integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
        ofFloat, toFloat, Fin.val_mk, canonical_fp32_load]
      simp [index, sourceAddress, start, width, heads, lanes] at cell
      rw [cell, read_bf]
      rfl
  · cases kind with
    | rotaryQuery => exact widen word
    | rotaryKey => exact widen word
    | latentQuery =>
      have lane : index % 512 = i % 512 := by
        cases seg <;> dsimp [index, sourceAddress, start, width, heads, lanes] <;> omega
      unfold OutputValue
      unfold InputValue outputWord at word
      rw [lane] at word
      have h := congrArg (fun (cell : Cell Word) => (cell.read .bf16).bf) word
      simpa only [read_bf, ForwardScoreWords.queryWord,
        local_mla_fa4_absorb_fwd.DotWords.absorbed] using congrArg (FP.cast .fp32 .ieeeValue) h
    | latentKey => exact congrArg (FP.cast .fp32 .ieeeValue) word

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (kind : Operand) (s : State Word) (data : Input kind s) :
    ∃ t, Trace (backend rest) limits (chunk seg kind) s t ∧ Packed seg kind t := by
  let rename := names seg kind
  let initial := relabel rename.symm s
  let final := evaluate rest seg kind (size seg kind) initial
  have checked : Input kind initial := by
    intro i live
    obtain ⟨v, seen, word⟩ := data i live
    exact ⟨v, (relabel_mem rename.symm s (origin kind) i).trans seen, word⟩
  have output := words rest seg kind (size seg kind) initial (Nat.le_refl _) checked
  have st : size seg kind ≤ limits (target seg kind) := by cases seg <;> cases kind <;> decide +kernel
  have ld : capacity kind ≤ limits (origin kind) := by cases kind <;> decide +kernel
  have caps : sourceBounds rename limits = limits := rfl
  refine ⟨relabel rename final.val, (source seg kind).transfer_trace (backend rest) limits s final.val
    final.property (caps.symm ▸ safe rest seg kind _ initial st ld), ?_⟩
  intro i live
  obtain ⟨v, seen, word⟩ := output i live
  exact ⟨v, (relabel_mem rename final.val (target seg kind) i).trans seen, word⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks
