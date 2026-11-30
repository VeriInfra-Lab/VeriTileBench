import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.PanelFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FirstPanel

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open ReferenceSource (limits)
open ProjectionSource (body machine)
open PanelFirstRow (First FirstRow weight16)
open Pointwise.Slice395
open Pointwise.Slice428

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

namespace Mask


private theorem position_offsets (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 0 < n) :
    (At400.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vadd_8" 0 =
      Cell.mk .int 12 := by
  simp only [At400.evaluate]
  erw [dense_at n "candidate_vadd_8" _ _ 0 inside]
  rfl

private theorem relative_positions (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 0 < n) (offset : s.mem "candidate_vadd_8" 0 = Cell.mk .int 12) :
    (At404.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vsub_9" 0 =
      Cell.mk .int 0 := by
  simp only [At404.evaluate]
  erw [dense_at n "candidate_vsub_9" _ _ 0 inside]
  erw [offset, Cell.read_same]
  rfl

private theorem first_mask (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 12 ≤ n) (relative : s.mem "candidate_vsub_9" 0 = Cell.mk .int 0) :
    ∀ i : Fin 12, (At408.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vgt" i.val =
      predicate (decide (i.val ≠ 0)) := by
  intro i
  have quot : i.val / 12 % 12 = 0 := by omega
  have rem : i.val % 12 = i.val := Nat.mod_eq_of_lt i.isLt
  simp only [At408.evaluate]
  erw [dense_at n "candidate_vgt" _ _ i.val (i.isLt.trans_le inside)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, numericLt, integralMod, integralFloorDiv,
    ofFloat, toFloat, quot, rem]
  erw [relative, Cell.read_same]
  have hi := i.isLt
  change Cell.mk .bool (decide (0 < (i.val : Int) % 12)) = Cell.mk .bool (decide (i.val ≠ 0))
  apply congrArg (Cell.mk .bool)
  apply Bool.decide_congr
  omega

theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) limits (slice body 400 12) s t ∧
      ∀ i : Fin 12, t.mem "candidate_vgt" i.val = predicate (decide (i.val ≠ 0)) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  let a := (At400.evaluate m 12 s).val
  let b := (At404.evaluate m 12 a).val
  let t := (At408.evaluate m 144 b).val
  exact ⟨t, next 400 8 4 (next 400 4 4 (At400.evaluate_trace m s) (At404.evaluate_trace m a))
    (At408.evaluate_trace m b),
    first_mask rest 144 b (by decide) (relative_positions rest 12 a (by decide)
      (position_offsets rest 12 s (by decide)))⟩

#axiomsClean execute
end Mask

theorem probabilities (rest : Algebra Word) (s : State Word)
    (scores : First s "candidate_vbmm_4" (fp scoreWord)) :
    ∃ t, Trace (machine rest) limits (slice body 395 38) s t ∧
      FirstRow t "candidate_vto_copy_31" 8 (fun j => bf (weight16 j)) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  let a := (At395.evaluate m 1152 s).val
  have ra := At395.evaluate_trace m s
  have scale := PanelFirstRow.scale rest s 1152 (by decide) scores
  obtain ⟨b, rb, mask⟩ := Mask.execute rest a
  have ready : First b "candidate_vmul_23" (fp scaledScore) := fun g =>
    (preserved (machine rest) "candidate_vmul_23" (g.val * 144) _
      (by decide +kernel) a b rb.ran).trans (scale g)
  let c := (At412.evaluate m 1152 b).val
  let d := (At417.evaluate m 1152 c).val
  let t := (At428.evaluate m 1152 d).val
  have rc := At412.evaluate_trace m b
  have rd := At417.evaluate_trace m c
  have rt := At428.evaluate_trace m d
  have afterMask := PanelFirstRow.mask rest b 1152 (by decide) mask ready
  have afterSoftmax := PanelFirstRow.softmax rest c 1152 (by decide) afterMask
  have throughMask := next 395 17 5 (next 395 5 12 ra rb) rc
  exact ⟨t, next 395 33 5 (next 395 22 11 throughMask rd) rt,
    PanelFirstRow.narrow rest 1152 d (by decide) afterSoftmax⟩

#axiomsClean probabilities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FirstPanel
