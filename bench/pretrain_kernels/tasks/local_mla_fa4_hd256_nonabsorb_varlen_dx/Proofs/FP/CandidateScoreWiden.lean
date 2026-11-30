import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.PackedWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.WideScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero widen)
open PackedWords (ScoreWords)
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev Segment := local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden.Segment

def width : Segment → Nat
  | .first => 48
  | .middle => 16
  | .last => 64

def start : Segment → Nat
  | .first => 0
  | .middle => 48
  | .last => 64

def offset : Segment → Nat
  | .first => 338
  | .middle => 394
  | .last => 450

def src (query : Bool) : RegionName :=
  if query then "candidate_vcat_6" else "candidate_vcat_7"

def dest : Segment → Bool → RegionName
  | .first, Bool.true => "candidate_vto_copy_22"
  | .first, Bool.false => "candidate_vto_copy_23"
  | .middle, Bool.true => "candidate_vto_copy_25"
  | .middle, Bool.false => "candidate_vto_copy_26"
  | .last, Bool.true => "candidate_vto_copy_28"
  | .last, Bool.false => "candidate_vto_copy_29"

def size (seg : Segment) : Nat := 8 * width seg * 256

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

private def register : Segment → Bool → String
  | .first, Bool.true => "r66"
  | .first, Bool.false => "r67"
  | .middle, Bool.true => "r77"
  | .middle, Bool.false => "r78"
  | .last, Bool.true => "r88"
  | .last, Bool.false => "r89"

private def swaps (seg : Segment) (query : Bool) : List (RegName × RegName) :=
  let stem := register seg query
  if stem = "r66" then []
  else [("r66_z", stem ++ "_z"), (stem ++ "_z", "r66_z"),
        ("r66_value", stem ++ "_value"), (stem ++ "_value", "r66_value")]

private def names (seg : Segment) (query : Bool) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg query)
      (by cases seg <;> cases query <;> decide +kernel)
      (by cases seg <;> cases query <;> decide +kernel)
      (by cases seg <;> cases query <;> decide +kernel)
      (by cases seg <;> cases query <;> decide +kernel), Equiv.refl _⟩

private def slice (width : Nat) (rows : Nat) (input output : RegionName) (sourceStart : Nat) :
    ComputeKernel :=
  if sourceStart = 0 then triton {
    r66_z = tl.arange($(rows))
    r66_value = tl.load($(input) + ((((r66_z / $(256)) % $(width)) * $(2048)) +
      (((r66_z / $(width * 256)) % $(8)) * $(256)) + (r66_z % $(256))), dtype=tl.bfloat16)
    r66_value = r66_value.to(tl.float32)
    r66_value = tl.broadcast_to(r66_value, [$(rows)])
    tl.store($(output) + r66_z, r66_value)
  } else triton {
    r66_z = tl.arange($(rows))
    r66_value = tl.load($(input) + ((((r66_z / $(256)) % $(width)) * $(2048)) +
      (((r66_z / $(width * 256)) % $(8)) * $(256)) + (r66_z % $(256)) + $(sourceStart * 2048)),
      dtype=tl.bfloat16)
    r66_value = r66_value.to(tl.float32)
    r66_value = tl.broadcast_to(r66_value, [$(rows)])
    tl.store($(output) + r66_z, r66_value)
  }

private def code (seg : Segment) (query : Bool) (rows : Nat) : ComputeKernel :=
  slice (width seg) rows (src query) (dest seg query) (start seg)

abbrev chunk (seg : Segment) (query : Bool) :=
  (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + if query then 0 else 5)).take 5

private theorem source (seg : Segment) (query : Bool) :
    ProgramCorrespondence (names seg query) (code seg query (size seg)).surfaceBody (chunk seg query) := by
  cases seg <;> cases query <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (query : Bool) (rows : Nat) (s : State Word) :
    { t : State Word // run (backend rest) (code seg query rows).surfaceBody s = some t } := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, slice, width, start, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (query : Bool) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (dest seg query)) :
    Safety.traceSafeList (backend rest) limits (code seg query rows).surfaceBody s := by
  have sourceFit : 262144 ≤ limits (src query) := by cases query <;> decide +kernel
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

def Widened (s : State Word) (seg : Segment) (query : Bool) : Prop :=
  ∀ i, i < size seg → ∃ v : FP.Value .fp32, s.mem (dest seg query) i = fp v ∧
    if i % 256 = 0 then v = headWord query else IsZero v

private theorem words (rest : Algebra Word) (seg : Segment) (query : Bool) (rows : Nat) (s : State Word)
    (fits : size seg ≤ rows) (raw : ScoreWords s (src query) query) :
    Widened (evaluate rest seg query rows s).val seg query := by
  intro i live
  let index := i / 256 % width seg * 2048 + i / (width seg * 256) % 8 * 256 +
    i % 256 + start seg * 2048
  have valid : index < 262144 := by cases seg <;> dsimp [index, width, start] <;> omega
  have same : index % 256 = i % 256 := by cases seg <;> dsimp [index, width, start] <;> omega
  obtain ⟨v, observed, channel⟩ := raw index valid
  rw [same] at channel
  refine ⟨FP.cast .fp32 .ieeeValue v, ?_, ?_⟩
  · cases seg
    all_goals
      simp only [evaluate]
      rw [dense_at rows _ _ _ i (live.trans_le fits)]
      simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
        integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe,
        ofFloat, toFloat, Fin.val_mk, canonical_fp32_load]
      dsimp [index, width, start] at observed
      try simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at observed
      rw [observed, read_bf]
      rfl
  · by_cases origin : i % 256 = 0
    · simp only [if_pos origin] at channel ⊢
      exact congrArg (FP.cast .fp32 .ieeeValue) channel
    · simp only [if_neg origin] at channel ⊢
      exact widen channel

attribute [local irreducible] evaluate relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (query : Bool) (s : State Word)
    (raw : ScoreWords s (src query) query) :
    ∃ t, Trace (backend rest) limits (chunk seg query) s t ∧ Widened t seg query := by
  let map := names seg query
  let start := relabel map.symm s
  let result := evaluate rest seg query (size seg) start
  have stays : (relabel map.symm s).mem = s.mem := by
    have fixed : map.symm.regions = Equiv.refl RegionName := rfl
    funext region offset
    have cell := relabel_mem map.symm s region offset
    rw [fixed] at cell
    exact cell
  have available : ScoreWords start (src query) query := by
    intro i live
    rw [stays]
    exact raw i live
  have data := words rest seg query (size seg) start (Nat.le_refl _) available
  have fit : size seg ≤ limits (dest seg query) := by cases seg <;> cases query <;> decide +kernel
  have caps : sourceBounds map limits = limits := rfl
  refine ⟨relabel map result.val, (source seg query).transfer_trace (backend rest) limits s result.val
    result.property (caps.symm ▸ safe rest seg query (size seg) start fit), ?_⟩
  intro i live
  obtain ⟨v, word, channel⟩ := data i live
  exact ⟨v, (relabel_mem map result.val (dest seg query) i).trans word, channel⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateScoreWiden
