import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientStages
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp read_fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization
  (probabilityCell causalRow causalLane)
open CandidateGradientDots (Half)
open CandidateGradientStages (evaluate layout)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 19500000
attribute [local irreducible] List.finRange

abbrev Zero16 (s : State Word) (r : RegionName) (n : Nat) := MemoryAs s r n (fun _ => bf plus16)
abbrev Zero32 (s : State Word) (r : RegionName) (n : Nat) := MemoryAs s r n (fun _ => fp zero32)

private theorem zero_fold {n : Nat} (read : Fin n → FP.Value .fp32)
    (zero : ∀ i, read i = zero32) :
    (List.finRange n).foldl (fun a j => FP.add .ieeeValue a (read j)) zero32 = zero32 := by
  apply foldl_fixed
  intro i _
  rw [zero]
  decide +kernel

private def packed (i : Nat) : Nat := i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem widen_cell (rest : Algebra Word) (s : State Word) (r : RegionName) (i : Nat)
    (input : Zero16 s r 131072) :
    Cell.mk .real ((model rest).cast (some .fp32) .bf16 .real ((s.mem r (packed i)).read .bf16)) =
      fp zero32 := by
  rw [input _ (by unfold packed; omega), read_bf]
  exact congrArg fp (by decide +kernel : FP.cast .fp32 .ieeeValue plus16 = zero32)

theorem widen (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (input : Zero16 s (layout half .widen).left 131072) :
    Zero32 (evaluate rest rows half .widen s).val (layout half .widen).output rows := by
  intro i live
  cases half <;> simp only [evaluate, layout] at input ⊢
  · rw [dense_at rows "candidate_vto_copy_31" _ _ i live]
    exact widen_cell rest s _ i input
  · rw [dense_at rows "candidate_vto_copy_33" _ _ i live]
    exact widen_cell rest s _ i input

private def packed_row (i : Nat) : Nat :=
  i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129 % 128

private theorem zero_literal (rest : Algebra Word) :
    (model rest).literal (some .fp32) .real 0.0 = (fp zero32).read .real :=
  (VeriTile.Triton.FP.NonAbsorbWideScore.mapped_literals
    (VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest (projectionRest (literalRest rest)))
    (some .fp32)).2.2.2.2.2.2.2.2.2

private theorem fp32_cast (rest : Algebra Word) (word : Word) :
    (model rest).cast (some .fp32) .real .real word = word :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same _ (some .fp32) .real word

private theorem pad_cell (rest : Algebra Word) (s : State Word) (r : RegionName) (i : Nat)
    (input : Zero32 s r 131072) :
    Cell.mk .real (if i % 129 < 128 then (s.mem r (packed_row i)).read .real
      else (model rest).literal (some .fp32) .real 0.0) = fp zero32 := by
  rw [input _ (by unfold packed_row; omega), zero_literal]
  split <;> rfl

theorem pad (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (input : Zero32 s (layout half .pad).left 131072) :
    Zero32 (evaluate rest rows half .pad s).val (layout half .pad).output rows := by
  intro i live
  cases half <;> simp only [evaluate, layout] at input ⊢
  · rw [dense_at rows "candidate_vslice_backward" _ _ i live]
    simpa only [bop, numericEq, numericLe, numericLt, natLe, natLt, Broadcast.leftIndex,
      Broadcast.rightIndex, TileShape.dropInsertedIndex, Fin.val_mk, Nat.zero_le,
      Nat.sub_zero, Nat.mod_one, decide_true, Bool.true_and, Bool.and_true, and_true, fp32_cast,
      packed_row] using pad_cell rest s _ i input
  · rw [dense_at rows "candidate_vslice_backward_1" _ _ i live]
    simpa only [bop, numericEq, numericLe, numericLt, natLe, natLt, Broadcast.leftIndex,
      Broadcast.rightIndex, TileShape.dropInsertedIndex, Fin.val_mk, Nat.zero_le,
      Nat.sub_zero, Nat.mod_one, decide_true, Bool.true_and, Bool.and_true, and_true, fp32_cast,
      packed_row] using pad_cell rest s _ i input

private def rowAddress (i lane : Nat) :=
  i / 16512 % 8 * 16512 + i / 129 % 128 * 129 + lane % 129

private theorem zero_probability (s : State Word) (r : RegionName) (i : Nat)
    (reads : MemoryAs s r 132096 probabilityCell) (inside : i < 132096) :
    FP.mul .ieeeValue zero32 ((s.mem r i).read .real).f32 = zero32 := by
  rw [reads i inside, probabilityCell, read_fp]
  exact CandidateGradientWords.zero_probability_product (causalRow i) (causalLane i)

private theorem row_gradient (s : State Word) (gradient probability : RegionName) (i : Nat)
    (g : Zero32 s gradient 132096) (p : MemoryAs s probability 132096 probabilityCell) :
    (List.finRange 129).foldl (fun acc lane => FP.add .ieeeValue acc
      (FP.mul .ieeeValue ((s.mem gradient (rowAddress i lane.val)).read .real).f32
        ((s.mem probability (rowAddress i lane.val)).read .real).f32)) zero32 = zero32 := by
  apply zero_fold
  intro lane
  have inside : rowAddress i lane.val < 132096 := by unfold rowAddress; omega
  rw [g _ inside, read_fp]
  exact zero_probability s probability _ p inside

private theorem derivative_cell (s : State Word) (gradient probability : RegionName) (i : Nat)
    (g : Zero32 s gradient 132096) (p : MemoryAs s probability 132096 probabilityCell) :
    FP.mul .ieeeValue
      (FP.sub .ieeeValue ((s.mem gradient (rowAddress i (i % 129))).read .real).f32
        ((List.finRange 129).foldl (fun acc lane => FP.add .ieeeValue acc
          (FP.mul .ieeeValue ((s.mem gradient (rowAddress i lane.val)).read .real).f32
            ((s.mem probability (rowAddress i lane.val)).read .real).f32)) zero32))
      ((s.mem probability (rowAddress i (i % 129))).read .real).f32 = zero32 := by
  have inside : rowAddress i (i % 129) < 132096 := by unfold rowAddress; omega
  rw [row_gradient s gradient probability i g p, g _ inside, read_fp]
  change FP.mul .ieeeValue (FP.sub .ieeeValue zero32 zero32) _ = _
  rw [show FP.sub .ieeeValue zero32 zero32 = zero32 by decide +kernel]
  exact zero_probability s probability _ p inside

theorem differentiate (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (g : Zero32 s (layout half .differentiate).left 132096)
    (p : MemoryAs s (layout half .differentiate).right 132096 probabilityCell) :
    Zero32 (evaluate rest rows half .differentiate s).val (layout half .differentiate).output rows := by
  intro i live
  have insert (j : Fin 129) :
      reduceIndex (shape := [rows, 129]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  cases half <;> simp only [evaluate, layout] at g p ⊢
  · rw [dense_at rows "candidate_vsoftmax_backward_data" _ _ i live]
    simpa only [rowAddress, insert, Fin.val_mk, Nat.mod_mod, canonical_fp32_load] using
      congrArg fp (derivative_cell s _ _ i g p)
  · rw [dense_at rows "candidate_vsoftmax_backward_data_1" _ _ i live]
    simpa only [rowAddress, insert, Fin.val_mk, Nat.mod_mod, canonical_fp32_load] using
      congrArg fp (derivative_cell s _ _ i g p)

theorem sum (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (rowsFit : rows ≤ 8) (input : Zero32 s (layout half .sum).left 132096) :
    Zero32 (evaluate rest rows half .sum s).val (layout half .sum).output rows := by
  intro i live
  have words : (List.finRange 128).foldl
      (fun acc lane => FP.add .ieeeValue acc
        ((s.mem (layout half .sum).left (i * 16512 + lane.val * 129 + 128)).read .real).f32) zero32 = zero32 := by
    apply zero_fold
    intro lane
    have hl := lane.isLt
    rw [input _ (by omega), read_fp]
    rfl
  have insert (j : Fin 128) :
      reduceIndex (shape := [rows, 128]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  cases half <;> simp only [evaluate, layout]
  · rw [dense_at rows "candidate_vsum_1" _ _ i live]
    simpa only [insert, Fin.val_mk, layout, canonical_fp32_load] using congrArg fp words
  · rw [dense_at rows "candidate_vsum_2" _ _ i live]
    simpa only [insert, Fin.val_mk, layout, canonical_fp32_load] using congrArg fp words

private theorem narrow_cell (rest : Algebra Word) (s : State Word) (r : RegionName) (i : Nat)
    (live : i < 8) (input : Zero32 s r 8) :
    Cell.mk .bf16 ((model rest).cast none .real .bf16 ((model rest).fp32Load ((s.mem r i).read .real))) =
      bf plus16 := by
  rw [input i live, read_fp]
  exact congrArg bf (by decide +kernel : FP.cast .bf16 .ieeeValue zero32 = plus16)

theorem narrow (rest : Algebra Word) (rows : Nat) (half : Half) (s : State Word)
    (rowsFit : rows ≤ 8) (input : Zero32 s (layout half .narrow).left 8) :
    Zero16 (evaluate rest rows half .narrow s).val (layout half .narrow).output rows := by
  intro i live
  cases half <;> simp only [evaluate, layout] at input ⊢
  · rw [dense_at rows "candidate_vto_copy_32" _ _ i live]
    exact narrow_cell rest s _ i (live.trans_le rowsFit) input
  · rw [dense_at rows "candidate_vto_copy_34" _ _ i live]
    exact narrow_cell rest s _ i (live.trans_le rowsFit) input

#axiomsClean widen
#axiomsClean pad
#axiomsClean differentiate
#axiomsClean sum
#axiomsClean narrow
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback
