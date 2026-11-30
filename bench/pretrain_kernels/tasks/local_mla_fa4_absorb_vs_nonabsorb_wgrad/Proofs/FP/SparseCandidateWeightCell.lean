import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateWeightTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightCell

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf indexed_loop witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_wgrad.CandidateWeightTile
open SparseCandidateJoinPlan (joinedWord)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 3300000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev Gradient (s : State Word) (part : Portion) :=
  MemoryAs s "candidate_vcat_9" 262144 (fun i => bf (joinedWord .value i))

abbrev Coefficients (s : State Word) :=
  MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf keyLatent)

abbrev Result (s : State Word) (part : Portion) :=
  part = .value → s.mem "candidate_vbmm_23" 0 = bf (FP.Value.ofBits .bf16 0x4001)

private abbrev groupStride : Nat := 524288

private def address {rows cols : Nat} (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * 524288 + i.1.val * 512 + i.2.1.val

private theorem injective_address (rows cols group : Nat) (fit : cols ≤ 512) :
    Function.Injective (@address rows cols group) := by
  intro i j loc
  have iFit := i.2.1.isLt
  have jFit := j.2.1.isLt
  unfold address at loc
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def gradientIndex (part : Portion) (row lane : Nat) : Nat :=
  let flat := row * 256 + lane
  match part with
  | .key => lane % 256 * 1536 + flat / 32768 % 8 * 192 + flat / 256 % 128
  | .value => lane % 256 * 1024 + flat / 32768 % 8 * 128 + flat / 256 % 128

private theorem gradient_fit (part : Portion) (row lane : Nat) : gradientIndex part row lane < sourceCount part := by
  have keyFit (a b c : Nat) : a % 256 * 1536 + b % 8 * 192 + c % 128 < 393216 := by omega
  have valueFit (a b c : Nat) : a % 256 * 1024 + b % 8 * 128 + c % 128 < 262144 := by omega
  cases part
  · exact keyFit lane ((row * 256 + lane) / 32768) ((row * 256 + lane) / 256)
  · exact valueFit lane ((row * 256 + lane) / 32768) ((row * 256 + lane) / 256)

private def coefficientIndex (lane col : Nat) : Nat :=
  let flat := lane * 512 + col
  let leading := flat / 512 % 256 * 512 + col % 512
  leading / 65536 % 2 * 65536 + flat / 512 % 128 * 512 + col % 512

private theorem coefficient_fit (lane col : Nat) : coefficientIndex lane col < 131072 := by
  have fit (a b c : Nat) : a % 2 * 65536 + b % 128 * 512 + c % 512 < 131072 := by omega
  exact fit (((lane * 512 + col) / 512 % 256 * 512 + col % 512) / 65536) ((lane * 512 + col) / 512) col

private theorem selected_gradient (lane : Fin 256) :
    joinedWord .value (gradientIndex .value 0 lane.val) =
      if lane.val < 2 then SparseValueWords.one16 else plus16 := by
  have live := lane.isLt
  have location : gradientIndex .value 0 lane.val = lane.val * 1024 := by
    have base : lane.val < 32768 := lane.isLt.trans (by decide)
    simp [gradientIndex, Nat.mod_eq_of_lt lane.isLt, Nat.div_eq_of_lt base, Nat.div_eq_of_lt lane.isLt]
  rw [location]
  by_cases first : lane.val < 2
  · have which : lane.val = 0 ∨ lane.val = 1 := by omega
    rcases which with z | one
    · have eq : lane = 0 := Fin.ext z
      rw [eq]
      decide +kernel
    · have eq : lane = 1 := Fin.ext one
      rw [eq]
      decide +kernel
  · rw [if_neg first]
    change (if lane.val * 1024 / 1024 % 256 < 128 then
      SparseCandidateValueCast.narrowed
        ((lane.val * 1024 / 1024 % 256 - 0) % 128 * 1024 +
          (lane.val * 1024 / 128) % 8 * 128 + lane.val * 1024 % 128)
      else plus16) = plus16
    split
    · rename_i active
      have index : (lane.val * 1024 / 1024 % 256 - 0) % 128 * 1024 +
          (lane.val * 1024 / 128) % 8 * 128 + lane.val * 1024 % 128 = lane.val * 1024 := by omega
      rw [index]
      have address : SparseCandidateValueCast.address (lane.val * 1024) = lane.val * 128 := by
        unfold SparseCandidateValueCast.address
        omega
      have inactive : ¬ (lane.val * 128 = 0 ∨ lane.val * 128 = 128) := by omega
      rw [SparseCandidateValueCast.narrowed, address, SparseCandidateValueDot.valueWord, if_neg inactive]
      decide +kernel
    · rfl

private abbrev numerical (rest : Algebra Word) :=
  witnessRest (withKeyWidth (argument rest))

private def lhs (rows : Nat) (s : State Word) : Values Word .bf16 [rows, 256] :=
  fun j => (s.mem "candidate_vcat_9" (gradientIndex .value j.1.val j.2.1.val)).read .bf16

private def rhs (cols : Nat) (s : State Word) : Values Word .bf16 [256, cols] :=
  fun j => (s.mem "candidate_vto_copy_20" (coefficientIndex j.1.val j.2.1.val)).read .bf16

private def coord : TileIndex [1024, 512] := (0, 0, PUnit.unit)

private def dotAt (M : Algebra Word) {rows cols : Nat} (s : State Word) (i : TileIndex [rows, cols]) : Word :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Triton.FP.NonAbsorbWideScore.arithmetic M)) .bf16 .bf16 [] (lhs rows s) (rhs cols s) i

private abbrev dotWord (M : Algebra Word) (s : State Word) := dotAt M s coord

private def narrow (M : Algebra Word) (w : Word) : Cell Word :=
  Cell.mk .bf16 ((VeriTile.Triton.FP.NonAbsorbWideScore.model M).cast none .fp32 .bf16 w)

private theorem exact_read (driver : Algebra Word) (s : State Word)
    (rows cols g : Nat) (i : TileIndex [rows, cols]) (axes : Axes rows cols .value s) (fit : cols ≤ 512) :
    (group_run driver rows cols .value s g axes).val.mem "candidate_vbmm_23" (address g i) =
      narrow (numerical driver) (dotAt (numerical driver) s i) := by
  simp only [group_run]
  refine (State.scatter_readback "candidate_vbmm_23" (address g) _ _ i
    (injective_address rows cols g fit)).trans ?_
  rfl

private theorem selected_sum (M : Algebra Word) (s : State Word)
    (left : Gradient s .value) (right : Coefficients s) :
    dotWord M s = store32 (FP.Value.ofBits .fp32 0x40010000) := by
  have mul (lane : Fin 256) :
      FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_9" (gradientIndex .value 0 lane.val)).read .bf16).bf)
        (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_20" (coefficientIndex lane.val 0)).read .bf16).bf) =
      if lane.val < 2 then FP.Value.ofBits .fp32 0x3f810000 else zero32 := by
    rw [left _ (gradient_fit .value 0 lane.val), right _ (coefficient_fit lane.val 0)]
    simp only [read_bf, selected_gradient]
    split <;> decide +kernel
  unfold dotWord dotAt
  apply SparseDot.bf16_first_two M
  · dsimp only [lhs, rhs, coord]
    have h0 := mul (0 : Fin 256)
    have h1 := mul (1 : Fin 256)
    simp only [Fin.val_zero, Fin.val_one] at h0 h1 ⊢
    rw [h0, h1]
    decide +kernel
  · intro lane after
    dsimp only [lhs, rhs, coord]
    simp only [Fin.val_zero]
    exact (mul lane).trans (if_neg (by omega))
  · decide +kernel

private theorem atZero (mem : Nat → Cell Word) (word : Cell Word)
    (observed : mem (address 0 coord) = word) : mem 0 = word :=
  (congrArg mem (show address 0 coord = 0 from rfl)).symm.trans observed

private theorem value_cell (rest : Algebra Word) (s : State Word)
    (axes : Axes 1024 512 .value s) (left : Gradient s .value) (right : Coefficients s) :
    (group_run rest 1024 512 .value s 0 axes).val.mem "candidate_vbmm_23" 0 =
      bf (FP.Value.ofBits .bf16 0x4001) := by
  let M := numerical rest
  have word : narrow M (dotWord M s) = bf (FP.Value.ofBits .bf16 0x4001) :=
    (congrArg (narrow M) (selected_sum M s left right)).trans
      (SparseDot.narrowed_word M (FP.Value.ofBits .fp32 0x40010000) _ (by decide +kernel))
  have read := exact_read rest s 1024 512 0 coord axes (Nat.le_refl _)
  exact atZero _ _ (read.trans word)

theorem at_cell (rest : Algebra Word) (part : Portion) (s : State Word)
    (axes : Axes (rowCount part) 512 part s) (left : Gradient s part) (right : Coefficients s) :
    Result (group_run rest (rowCount part) 512 part s 0 axes).val part := by
  intro observed
  subst part
  exact value_cell rest s axes left right

#axiomsClean at_cell
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightCell
