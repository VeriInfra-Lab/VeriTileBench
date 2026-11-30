import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowCandidateDot

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_absorb_dx
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp canonical_fp32_load indexed_loop read_fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open CandidateScores (backend)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad
open SparseOverflowWords (candidateTerm projected max16 max32)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (fp32)
open local_mla_fa4_absorb_dx.CandidateInputAdjoint.Value

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6500000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def wideUpstream (i : Nat) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (projected (CandidateGradientFirstCasts.address .upstream i))

private def keyOf (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩

def valueWord (i : Nat) : FP.Value .fp32 :=
  if i / 16384 = 0 ∧ i % 128 = 0 then
    FP.add .ieeeValue (candidateTerm 1 (keyOf i)) (candidateTerm 2 (keyOf i))
  else zero32

private theorem widened (i : Nat) (fit : i < 131072) :
    wideUpstream i = if i = 128 ∨ i = 256 then max32 else zero32 := by
  unfold wideUpstream projected
  simp only [CandidateGradientFirstCasts.address]
  have selected :
      (i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128 = 1024 ∨
       i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128 = 2048) ↔
      i = 128 ∨ i = 256 := by omega
  by_cases positive : i = 128 ∨ i = 256
  · rw [if_pos (selected.mpr positive), if_pos positive]
    rfl
  · rw [if_neg (fun h => positive (selected.mp h)), if_neg positive]
    decide +kernel

private def leftAddress (g row lane : Nat) : Nat :=
  let i := g % 8 * 16384 + row * 128 + lane
  i / 16384 % 8 * 16384 + i % 128 * 128 + i / 128 % 128

private def rightAddress (g col lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + col
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem indexed_product (g row col lane : Nat) (hg : g < 8) (hr : row < 128)
    (hc : col < 128) (hl : lane < 128) :
    FP.mul .ieeeValue (CandidateGradientNormalizeWords.probability (leftAddress g row lane))
      (wideUpstream (rightAddress g col lane)) =
      if g = 0 ∧ col = 0 then
        if lane = 1 then candidateTerm 1 ⟨row, hr⟩
        else if lane = 2 then candidateTerm 2 ⟨row, hr⟩ else zero32
      else zero32 := by
  have indexL : leftAddress g row lane = g * 16384 + lane * 128 + row := by
    dsimp only [leftAddress]; omega
  have indexR : rightAddress g col lane = g * 16384 + lane * 128 + col := by
    dsimp only [rightAddress]; omega
  rw [indexL, indexR, widened _ (by omega)]
  have zero (i : Nat) : FP.mul .ieeeValue (CandidateGradientNormalizeWords.probability i) zero32 = zero32 := by
    unfold CandidateGradientNormalizeWords.probability
    split <;> decide +kernel
  by_cases live : g = 0 ∧ col = 0
  · rcases live with ⟨rfl, rfl⟩
    by_cases one : lane = 1
    · subst lane
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, if_true, and_self, true_or, or_true,
        Nat.reduceMul, Nat.one_mul, candidateTerm, Fin.val_one]
    · by_cases two : lane = 2
      · subst lane
        change _ = _
        simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, if_true, if_false, and_self, true_or,
          or_true, Nat.reduceMul, candidateTerm, Nat.reduceEqDiff]
        rfl
      · have blank : ¬ (0 * 16384 + lane * 128 + 0 = 128 ∨ 0 * 16384 + lane * 128 + 0 = 256) := by omega
        rw [if_neg blank, if_pos ⟨rfl,rfl⟩, if_neg one, if_neg two, zero]
  · have blank : ¬ (g * 16384 + lane * 128 + col = 128 ∨ g * 16384 + lane * 128 + col = 256) := by omega
    rw [if_neg blank, if_neg live, zero]

private structure Inputs (s : State Word) : Prop where
  weights : MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i))
  upstream : MemoryAs s "candidate_vto_copy_39" 131072 (fun i => fp (wideUpstream i))

private abbrev Result (s : State Word) (count : Nat) :=
  MemoryAs s "candidate_vbmm_14" count (fun i => fp (valueWord i))

private def address {rows cols : Nat} (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * 16384 + i.1.val * 128 + i.2.1.val

private theorem distinct_addresses (g rows cols : Nat) (fit : cols ≤ 128) :
    Function.Injective (@address rows cols g) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem left_fit (a b c : Nat) : a % 8 * 16384 + b % 128 * 128 + c % 128 < 131072 := by omega
private theorem right_fit (a b c : Nat) : a % 8 * 16384 + b % 128 * 128 + c % 128 < 131072 := by omega

private abbrev numerical (rest : Algebra Word) :=
  VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest (withKeyWidth (CandidateScores.argument rest))

private theorem group_word (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (live : g < 8) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (input : Inputs s) (i : TileIndex [rows, cols]) :
    (group_run rest rows cols s g axes).val.mem "candidate_vbmm_14" (address g i) = fp (valueWord (address g i)) := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_14" (address g) _ _ i (distinct_addresses g rows cols colsFit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  have rowBound := i.1.isLt.trans_le rowsFit
  have colBound := i.2.1.isLt.trans_le colsFit
  have product (lane : Fin 128) :
      FP.mul .ieeeValue ((s.mem "candidate_vexp" (leftAddress g i.1.val lane.val)).read .real).f32
        ((s.mem "candidate_vto_copy_39" (rightAddress g i.2.1.val lane.val)).read .real).f32 =
      if g = 0 ∧ i.2.1.val = 0 then
        if lane.val = 1 then candidateTerm 1 ⟨i.1.val, rowBound⟩
        else if lane.val = 2 then candidateTerm 2 ⟨i.1.val, rowBound⟩ else zero32
      else zero32 := by
    have boundsL : leftAddress g i.1.val lane.val < 131072 := by dsimp only [leftAddress]; omega
    have boundsR : rightAddress g i.2.1.val lane.val < 131072 := by dsimp only [rightAddress]; omega
    rw [input.weights _ boundsL, input.upstream _ boundsR]
    simp only [read_fp]
    exact indexed_product g i.1.val i.2.1.val lane.val live rowBound colBound lane.isLt
  have atKey : keyOf (address g i) = ⟨i.1.val, rowBound⟩ := by
    apply Fin.ext
    dsimp only [keyOf, address]
    omega
  have active : ((address g i) / 16384 = 0 ∧ (address g i) % 128 = 0) ↔
      g = 0 ∧ i.2.1.val = 0 := by dsimp only [address]; omega
  apply congrArg (Cell.mk .real)
  by_cases visible : g = 0 ∧ i.2.1.val = 0
  · rw [valueWord, if_pos (active.mpr visible), atKey]
    apply SparseOverflowReduction.candidate_dot (numerical rest)
    intro lane
    exact (product lane).trans (if_pos visible)
  · rw [valueWord, if_neg (fun h => visible (active.mp h))]
    apply fp32 (numerical rest) (by decide)
    intro lane
    exact (product lane).trans (if_neg visible)

private theorem group_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm_14" ∨ ∀ i : TileIndex [rows, cols], offset ≠ address g i) :
    (group_run rest rows cols s g axes).val.mem r offset = s.mem r offset := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_14" (address g) _ _ r offset
    (outside.imp_right fun h i _ => h i) _

private structure Progress (seed : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes 128 128 s
  words : Result s (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_14" → s.mem r i = seed.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Inputs s) (source0 : 131072 ≤ b "candidate_vexp")
    (source1 : 131072 ≤ b "candidate_vto_copy_39") (out : 131072 ≤ b "candidate_vbmm_14") :
    ∃ t, Trace (backend rest) b (code 128 128).surfaceBody s t ∧ Result t 131072 := by
  let a := prepare rest 128 128 s
  have first : Trace (backend rest) b (axesCode 128 128) s a.val :=
    ⟨a.property, prepare_safe rest 128 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have start : Progress s 0 a.val :=
    ⟨axes_ready rest 128 128 s, fun _ i => (Nat.not_lt_zero _ i).elim,
      fun r i _ => congrFun (congrFun same r) i⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (before : Progress s g p) :
      ∃ t, Trace (backend rest) b (groupCode 128 128)
        (p.setReg "r104_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let work := group_run rest 128 128 p g before.axes
    have ran : Trace (backend rest) b (groupCode 128 128)
        (p.setReg "r104_group" .nat [] (fun _ => g)) work.val :=
      ⟨work.property, group_safe rest 128 128 p g before.axes b
        (Nat.le_refl _) (Nat.le_refl _) live source0 source1 out⟩
    have inputHere : Inputs p :=
      ⟨fun i hi => (before.frame _ _ (by decide : ("candidate_vexp" : RegionName) ≠ "candidate_vbmm_14")).trans (input.weights i hi),
        fun i hi => (before.frame _ _ (by decide : ("candidate_vto_copy_39" : RegionName) ≠ "candidate_vbmm_14")).trans (input.upstream i hi)⟩
    refine ⟨work.val, ran, keep_axes rest 128 128 p g before.axes, ?_, ?_⟩
    · intro i inside
      by_cases previous : i < g * 16384
      · have untouched (j : TileIndex [128, 128]) : i ≠ address g j := by unfold address; omega
        exact (group_frame rest 128 128 p g before.axes _ i (Or.inr untouched)).trans
          (before.words i previous)
      · let localIndex := i - g * 16384
        have fit : localIndex < 16384 := by unfold localIndex; omega
        let j := FP.DenseTile.matrixIndex 128 128 localIndex fit
        have flat : j.1.val * 128 + j.2.1.val = localIndex := by
          simpa only [j, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
            FP.DenseTile.matrixIndex_offset 128 128 localIndex fit
        have location : address g j = i := by
          unfold address
          unfold localIndex at flat
          omega
        have readback := group_word rest 128 128 p g before.axes live (Nat.le_refl _) (Nat.le_refl _) inputHere j
        exact (congrArg (work.val.mem "candidate_vbmm_14") location).symm.trans
          (readback.trans (congrArg (fun k => fp (valueWord k)) location))
    · intro r off different
      exact (group_frame rest 128 128 p g before.axes r off (Or.inl different)).trans
        (before.frame r off different)
  obtain ⟨t, tail, done⟩ := indexed_loop (backend rest) b "r104_group" 8 (groupCode 128 128)
    (Progress s) a.val start each
  have ran : Trace (backend rest) b (code 128 128).surfaceBody s t := by
    rw [partition]
    exact first.concat tail
  exact ⟨t, ran, done.words⟩

theorem actual (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i)))
    (upstream : MemoryAs s "candidate_vto_copy_39" 131072 (fun i => fp (wideUpstream i))) :
    ∃ t, Trace (backend rest) local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
      ((local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.candidate.surfaceBody.drop 540).take 4) s t ∧
      MemoryAs t "candidate_vbmm_14" 131072 (fun i => fp (valueWord i)) := by
  have pinned : (code 128 128).surfaceBody =
      (local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.candidate.surfaceBody.drop 540).take 4 := rfl
  obtain ⟨t, ran, words⟩ := execute rest local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds s
    ⟨weights, upstream⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, pinned ▸ ran, words⟩

theorem first_output : valueWord 0 = VeriTile.Triton.FP.FA4MLA.positiveInfinity := by decide +kernel
#axiomsClean actual
#axiomsClean first_output
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowCandidateDot
