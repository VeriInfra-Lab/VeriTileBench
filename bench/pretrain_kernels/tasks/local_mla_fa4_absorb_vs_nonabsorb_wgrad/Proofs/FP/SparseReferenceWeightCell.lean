import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceWeightTile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterValueEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceWeightCell

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf indexed_loop witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open SparseReferenceWeightTile
open SparseReferencePlacement

noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 3300000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev Gradient (s : State Word) (part : Portion) :=
  MemoryAs s "vadd_8" 262144 (fun i => bf (ScatterValueEarlier.scattered i))

abbrev Coefficients (s : State Word) :=
  MemoryAs s "vto_copy_20" 131072 (fun _ => bf keyLatent)

abbrev Result (s : State Word) (part : Portion) :=
  part = .value → s.mem "vbmm_12" 0 = bf (FP.Value.ofBits .bf16 0x3f81)

private abbrev groupStride : Nat := 524288

private def address {rows cols : Nat} (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * 524288 + i.1.val * 1024 + i.2.1.val

private theorem injective_address (rows cols group : Nat) (fit : cols ≤ 1024) :
    Function.Injective (@address rows cols group) := by
  intro i j loc
  have iFit := i.2.1.isLt
  have jFit := j.2.1.isLt
  unfold address at loc
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def gradientIndex (lane col : Nat) : Nat :=
  let flat := lane * 1024 + col
  flat / 1024 % 256 * 1024 + flat / 128 % 8 * 128 + flat % 128

private def coefficientIndex (row lane : Nat) : Nat :=
  let block := (lane * 512 + row) / 512
  let leading := block % 256 * 512 + row % 512
  leading / 65536 % 2 * 65536 + block % 128 * 512 + row % 512

private theorem coefficient_fit (row lane : Nat) : coefficientIndex row lane < 131072 := by
  dsimp only [coefficientIndex]
  omega

private theorem gradient_fit (lane col : Nat) : gradientIndex lane col < 262144 := by
  dsimp only [gradientIndex]
  omega

private theorem selected_gradient (lane : Fin 256) :
    ScatterValueEarlier.scattered (gradientIndex lane.val 0) =
      if lane.val < 2 then SparseValueWords.half16 else plus16 := by
  have loc : gradientIndex lane.val 0 = lane.val * 1024 := by
    dsimp only [gradientIndex]
    have live := lane.isLt
    omega
  rw [loc, ScatterValueEarlier.scattered]
  have bits : (lane.val * 1024 = 0 ∨ lane.val * 1024 = 1024) ↔ lane.val < 2 := by omega
  by_cases active : lane.val < 2
  · rw [if_pos (bits.mpr active), if_pos active]
    rfl
  · rw [if_neg (fun on => active (bits.mp on)), if_neg active]

private def lhs (rows : Nat) (s : State Word) : Values Word .bf16 [rows, 256] :=
  fun j => (s.mem "vto_copy_20" (coefficientIndex j.1.val j.2.1.val)).read .bf16

private def rhs (cols : Nat) (s : State Word) : Values Word .bf16 [256, cols] :=
  fun j => (s.mem "vadd_8" (gradientIndex j.1.val j.2.1.val)).read .bf16

private def coord : TileIndex [512, 1024] := (0, 0, PUnit.unit)

private def dotAt (M : Algebra Word) {rows cols : Nat} (s : State Word) (i : TileIndex [rows, cols]) : Word :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Triton.FP.NonAbsorbWideScore.arithmetic M)) .bf16 .bf16 [] (lhs rows s) (rhs cols s) i

private abbrev dotWord (M : Algebra Word) (s : State Word) := dotAt M s coord

private def narrow (M : Algebra Word) (w : Word) : Cell Word :=
  Cell.mk .bf16 ((VeriTile.Triton.FP.NonAbsorbWideScore.model M).cast none .fp32 .bf16 w)

private theorem exact_read (driver : Algebra Word) (s : State Word)
    (rows cols g : Nat) (i : TileIndex [rows, cols]) (axes : Axes rows cols .value s) (fit : cols ≤ 1024) :
    (group_run driver rows cols .value s g axes).val.mem "vbmm_12" (address g i) =
      narrow (driver) (dotAt (driver) s i) := by
  simp only [group_run]
  refine (State.scatter_readback "vbmm_12" (address g) _ _ i
    (injective_address rows cols g fit)).trans ?_
  rfl

private theorem selected_sum (M : Algebra Word) (s : State Word)
    (left : Gradient s .value) (right : Coefficients s) :
    dotWord M s = store32 (FP.Value.ofBits .fp32 0x3f810000) := by
  have mul (lane : Fin 256) :
      FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue ((s.mem "vto_copy_20" (coefficientIndex 0 lane.val)).read .bf16).bf)
        (FP.cast .fp32 .ieeeValue ((s.mem "vadd_8" (gradientIndex lane.val 0)).read .bf16).bf) =
      if lane.val < 2 then FP.Value.ofBits .fp32 0x3f010000 else zero32 := by
    rw [right _ (coefficient_fit 0 lane.val), left _ (gradient_fit lane.val 0)]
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

private theorem value_cell (M : Algebra Word) (s : State Word)
    (axes : Axes 512 1024 .value s) (left : Gradient s .value) (right : Coefficients s) :
    (group_run M 512 1024 .value s 0 axes).val.mem "vbmm_12" 0 =
      bf (FP.Value.ofBits .bf16 0x3f81) := by
  have word : narrow M (dotWord M s) = bf (FP.Value.ofBits .bf16 0x3f81) :=
    (congrArg (narrow M) (selected_sum M s left right)).trans
      (SparseDot.narrowed_word M (FP.Value.ofBits .fp32 0x3f810000) _ (by decide +kernel))
  have read := exact_read M s 512 1024 0 coord axes (Nat.le_refl _)
  exact atZero _ _ (read.trans word)

theorem at_cell (M : Algebra Word) (part : Portion) (s : State Word)
    (axes : Axes (rowCount part) 1024 part s) (left : Gradient s part) (right : Coefficients s) :
    Result (group_run M (rowCount part) 1024 part s 0 axes).val part := by
  intro observed
  subst part
  exact value_cell M s axes left right

#axiomsClean at_cell
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceWeightCell
