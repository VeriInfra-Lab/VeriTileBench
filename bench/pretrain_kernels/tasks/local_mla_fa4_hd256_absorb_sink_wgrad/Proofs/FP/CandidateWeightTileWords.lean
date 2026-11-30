import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateWeightTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTileWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf indexed_loop)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateWeightTile

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 3300000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev Gradient (s : State Word) (part : Portion) :=
  MemoryAs s (sourceRegion part) 524288 (fun _ => bf plus16)

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)

abbrev Result (s : State Word) (part : Portion) :=
  MemoryAs s (resultRegion part) (rowCount part * 512) (fun _ => bf plus16)

private def groupStride : Portion → Nat
  | .key => 786432
  | .value => 1048576

private def address {rows cols : Nat} (base : Nat) (i : TileIndex [rows, cols]) : Nat :=
  base + i.1.val * 512 + i.2.1.val

private theorem injective_address (rows cols base : Nat) (fit : cols ≤ 512) :
    Function.Injective (@address rows cols base) := by
  intro i j loc
  have iFit := i.2.1.isLt
  have jFit := j.2.1.isLt
  unfold address at loc
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def gradientIndex (part : Portion) (row lane : Nat) : Nat :=
  let flat := row * 256 + lane
  match part with
  | .key => lane % 256 * 2048 + flat / 49152 % 8 * 256 + flat / 256 % 192
  | .value => lane % 256 * 2048 + flat / 65536 % 8 * 256 + flat / 256 % 256

private theorem gradient_fit (part : Portion) (row lane : Nat) : gradientIndex part row lane < 524288 := by
  have keyFit (a b c : Nat) : a % 256 * 2048 + b % 8 * 256 + c % 192 < 524288 := by omega
  have valueFit (a b c : Nat) : a % 256 * 2048 + b % 8 * 256 + c % 256 < 524288 := by omega
  cases part
  · exact keyFit lane ((row * 256 + lane) / 49152) ((row * 256 + lane) / 256)
  · exact valueFit lane ((row * 256 + lane) / 65536) ((row * 256 + lane) / 256)

private def coefficientIndex (lane col : Nat) : Nat :=
  let flat := lane * 512 + col
  let leading := flat / 512 % 256 * 512 + col % 512
  leading / 65536 % 2 * 65536 + flat / 512 % 128 * 512 + col % 512

private theorem coefficient_fit (lane col : Nat) : coefficientIndex lane col < 131072 := by
  have fit (a b c : Nat) : a % 2 * 65536 + b % 128 * 512 + c % 512 < 131072 := by omega
  exact fit (((lane * 512 + col) / 512 % 256 * 512 + col % 512) / 65536) ((lane * 512 + col) / 512) col

private theorem zero_term :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16)
      (FP.cast .fp32 .ieeeValue keyLatent) = zero32 := by decide +kernel

private theorem product_zero (part : Portion) (s : State Word) (row col lane : Nat)
    (left : Gradient s part) (right : Coefficients s) :
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem (sourceRegion part) (gradientIndex part row lane)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_22" (coefficientIndex lane col)).read .bf16).bf) = zero32 := by
  rw [left _ (gradient_fit part row lane), right _ (coefficient_fit lane col)]
  simp only [read_bf]
  exact zero_term

private abbrev numerical (rest : Algebra Word) :=
  withBf16Sums (primitive (withKeyWidth (withLog rest)))

private theorem at_cell (rest : Algebra Word) (rows cols : Nat) (part : Portion) (s : State Word)
    (group : Nat) (axes : Axes rows cols part s) (fit : cols ≤ 512)
    (left : Gradient s part) (right : Coefficients s) (i : TileIndex [rows, cols]) :
    (group_run rest rows cols part s group axes).val.mem (resultRegion part)
      (address (group * groupStride part) i) = bf plus16 := by
  cases part
  · simp only [group_run, resultRegion, groupStride]
    refine (State.scatter_readback "candidate_vbmm_22" (address (group * 786432)) _ _ i
      (injective_address rows cols _ fit)).trans ?_
    try dsimp only
    apply ZeroDot.bf16 (numerical rest) (show 0 < 256 by decide)
    intro lane
    exact product_zero .key s i.1.val i.2.1.val lane.val left right
  · simp only [group_run, resultRegion, groupStride]
    refine (State.scatter_readback "candidate_vbmm_23" (address (group * 1048576)) _ _ i
      (injective_address rows cols _ fit)).trans ?_
    try dsimp only
    apply ZeroDot.bf16 (numerical rest) (show 0 < 256 by decide)
    intro lane
    exact product_zero .value s i.1.val i.2.1.val lane.val left right

private theorem all_cells (rest : Algebra Word) (part : Portion) (s : State Word)
    (axes : Axes (rowCount part) 512 part s) (left : Gradient s part) (right : Coefficients s) :
    Result (group_run rest (rowCount part) 512 part s 0 axes).val part := by
  intro i live
  let j := FP.DenseTile.matrixIndex (rowCount part) 512 i live
  have loc : address 0 j = i := by
    simpa only [address, j, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero, Nat.zero_add]
      using FP.DenseTile.matrixIndex_offset (rowCount part) 512 i live
  rw [← loc]
  simpa only [Nat.zero_mul] using at_cell rest (rowCount part) 512 part s 0 axes (Nat.le_refl _) left right j

private abbrev limits := WitnessInput.bounds

private def Progress (part : Portion) (g : Nat) (s : State Word) : Prop :=
  if g = 0 then Axes (rowCount part) 512 part s ∧ Gradient s part ∧ Coefficients s else Result s part

attribute [local irreducible] prepare group_run Kernels.candidate in
theorem execute (rest : Algebra Word) (part : Portion) (s : State Word)
    (left : Gradient s part) (right : Coefficients s) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset part)).take 4) s t ∧
      Result t part := by
  let rows := rowCount part
  let a := prepare rest rows 512 part s
  have trace : Trace (backend rest) limits (axesCode rows 512 part) s a.val :=
    ⟨a.property, prepare_safe rest rows 512 part s limits⟩
  have mem : a.val.mem = s.mem := by
    unfold a rows prepare
    cases part <;> rfl
  have start : Progress part 0 a.val := by
    simp only [Progress]
    exact ⟨axes_ready rest rows 512 part s, fun i live => (congrFun (congrFun mem _) i).trans (left i live),
      fun i live => (congrFun (congrFun mem _) i).trans (right i live)⟩
  have advance (g : Nat) (p : State Word) (live : g < 1) (before : Progress part g p) :
      ∃ t, Trace (backend rest) limits (groupCode rows 512 part)
        (p.setReg (groupName part) .nat [] (fun _ => g)) t ∧ Progress part (g + 1) t := by
    have gZero : g = 0 := by omega
    subst g
    simp only [Progress] at before
    obtain ⟨axes, lhs, rhs⟩ := before
    let t := group_run rest rows 512 part p 0 axes
    have ran : Trace (backend rest) limits (groupCode rows 512 part)
        (p.setReg (groupName part) .nat [] (fun _ => 0)) t.val :=
      ⟨t.property, group_safe rest rows 512 part p 0 axes limits (Nat.le_refl _) (Nat.le_refl _) rfl
        (by cases part <;> decide +kernel) (by decide +kernel) (by cases part <;> decide +kernel)⟩
    exact ⟨t.val, ran, all_cells rest part p axes lhs rhs⟩
  obtain ⟨t, tail, result⟩ := indexed_loop (backend rest) limits (groupName part) 1 (groupCode rows 512 part)
    (Progress part) a.val start advance
  have combined : Trace (backend rest) limits (code rows 512 part).surfaceBody s t := by
    rw [partition]
    exact trace.concat tail
  exact ⟨t, pin combined (source part), result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTileWords
