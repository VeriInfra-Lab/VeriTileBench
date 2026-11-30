import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.PanelFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.PanelPacking

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FirstPanel

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open Matrix.FirstPanel
open ReferenceSource (slice limits)
open ProjectionSource (body machine)
open CandidatePrefix (next keep)
open PanelFirstRow (First FirstRow weight16)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

theorem pack_and_score (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (input : ProjectedRun.Result "candidate_" s)
    (query : ZeroMemory s "candidate_vadd_6" 512)
    (latent : KeyReorder.Latent s KeyReorder.output)
    (rotary : KeyReorder.Rotary s KeyReorder.output) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 363 36) s t ∧
      First t "candidate_vbmm_3" (fp zero32) ∧ First t "candidate_vmm_3" (fp scoreWord) := by
  let m := AngleWords.base rest
  obtain ⟨a, runA, absorption, frame⟩ := At363.execute_formed m reuse s input.query input.keyHeads
  have queryA : ZeroMemory a "candidate_vadd_6" 512 := by
    intro i hi
    obtain ⟨sign, word⟩ := query i hi
    exact ⟨sign, (frame _ i (Or.inl (by decide))).trans word⟩
  let b := (Pointwise.Slice367.At367.evaluate m 6144 reuse a).val
  let c := (Pointwise.Slice367.At372.evaluate m 768 reuse b).val
  have rb := Pointwise.Slice367.At367.evaluate_trace m reuse a
  have rc := Pointwise.Slice367.At372.evaluate_trace m reuse b
  have rotaryB : KeyReorder.Rotary b KeyReorder.output := by
    intro i
    obtain ⟨sign, word⟩ := rotary i
    exact ⟨sign, (preserved (machine rest) KeyReorder.output (512 + i.val) _
      (by cases reuse <;> decide +kernel) s b (next 363 4 5 runA rb).ran).trans word⟩
  have zeroB := PanelPacking.query_rotation rest 6144 reuse a (by decide) queryA
  have zeroC := PanelPacking.key_rotation rest 768 reuse b (by decide) rotaryB
  have zeroQueryC : At377.QueryOrigin c := by
    intro g i
    obtain ⟨sign, word⟩ := zeroB g i
    exact ⟨sign, (preserved (machine rest) "candidate_vto_copy_29" (g.val * 768 + i.val) _
      (by cases reuse <;> decide +kernel) b c rc.ran).trans word⟩
  obtain ⟨d, rd, scores, _⟩ := At377.execute_scored m reuse c zeroQueryC zeroC
  let e := (Pointwise.Slice367.At381.evaluate m 49152 reuse d).val
  let f := (Pointwise.Slice367.At386.evaluate m 6144 reuse e).val
  have re := Pointwise.Slice367.At381.evaluate_trace m reuse d
  have rf := Pointwise.Slice367.At386.evaluate_trace m reuse e
  have throughRotary := next 363 14 4 (next 363 9 5 (next 363 4 5 runA rb) rc) rd
  have throughPackQ := next 363 18 5 throughRotary re
  have absorptionD := keep (next 367 10 4 (next 367 5 5 rb rc) rd)
    (by cases reuse <;> decide +kernel) absorption
  have queryWordsE := PanelPacking.query_latent rest 49152 reuse d (by decide) absorptionD
  have latentE : KeyReorder.Latent e KeyReorder.output := fun i hi lane =>
    (preserved (machine rest) KeyReorder.output i _ (by cases reuse <;> decide +kernel) s e
      throughPackQ.ran).trans (latent i hi lane)
  have keyWordsF := PanelPacking.key_latent rest 6144 reuse e (by decide) latentE
  obtain ⟨t, rt, logits⟩ := At391.execute_scored m reuse f
    (keep rf (by cases reuse <;> decide +kernel) queryWordsE) keyWordsF
  have logitsTail := next 381 10 8 (next 381 5 5 re rf) rt
  refine ⟨t, next 363 28 8 (next 363 23 5 throughPackQ rf) rt, ?_, ?_⟩
  · intro g
    exact (preserved (machine rest) "candidate_vbmm_3" (g.val * 144) _ (by cases reuse <;> decide +kernel)
      d t logitsTail.ran).trans (scores g)
  · intro g
    have hi := g.isLt
    exact logits (g.val * 144) (by omega)

namespace Mask

open Pointwise.FirstPanel

private theorem position_offsets (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (inside : 0 < n) :
    (At409.evaluate (AngleWords.base rest) n reuse s).val.mem "candidate_vadd_9" 0 =
      Cell.mk .int 12 := by
  simp only [At409.evaluate]
  erw [dense_at n "candidate_vadd_9" _ _ 0 inside]
  rfl

private theorem relative_positions (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (inside : 0 < n) (offset : s.mem "candidate_vadd_9" 0 = Cell.mk .int 12) :
    (At413.evaluate (AngleWords.base rest) n reuse s).val.mem "candidate_vsub_9" 0 =
      Cell.mk .int 0 := by
  simp only [At413.evaluate]
  erw [dense_at n "candidate_vsub_9" _ _ 0 inside]
  erw [offset, Cell.read_same]
  rfl

private theorem first_mask (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (inside : 12 ≤ n) (relative : s.mem "candidate_vsub_9" 0 = Cell.mk .int 0) :
    ∀ i : Fin 12, (At417.evaluate (AngleWords.base rest) n reuse s).val.mem "candidate_vgt" i.val =
      predicate (decide (i.val ≠ 0)) := by
  intro i
  have quot : i.val / 12 % 12 = 0 := by omega
  have rem : i.val % 12 = i.val := Nat.mod_eq_of_lt i.isLt
  simp only [At417.evaluate]
  erw [dense_at n "candidate_vgt" _ _ i.val (i.isLt.trans_le inside)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, numericLt, integralMod, integralFloorDiv,
    ofFloat, toFloat, quot, rem]
  erw [relative, Cell.read_same]
  have hi := i.isLt
  change Cell.mk .bool (decide (0 < (i.val : Int) % 12)) = Cell.mk .bool (decide (i.val ≠ 0))
  apply congrArg (Cell.mk .bool)
  apply Bool.decide_congr
  omega

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 409 12) s t ∧
      ∀ i : Fin 12, t.mem "candidate_vgt" i.val = predicate (decide (i.val ≠ 0)) := by
  let m := AngleWords.base rest
  let a := (At409.evaluate m 12 reuse s).val
  let b := (At413.evaluate m 12 reuse a).val
  let t := (At417.evaluate m 144 reuse b).val
  exact ⟨t, next 409 8 4 (next 409 4 4 (At409.evaluate_trace m reuse s) (At413.evaluate_trace m reuse a))
    (At417.evaluate_trace m reuse b),
    first_mask rest 144 reuse b (by decide) (relative_positions rest 12 reuse a (by decide)
      (position_offsets rest 12 reuse s (by decide)))⟩

#axiomsClean execute
end Mask

theorem probabilities (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (rotary : First s "candidate_vbmm_3" (fp zero32)) (latent : First s "candidate_vmm_3" (fp scoreWord)) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 399 43) s t ∧
      FirstRow t "candidate_vto_copy_33" 8 (fun j => bf (weight16 j)) := by
  let m := AngleWords.base rest
  let a := (Pointwise.FirstPanel.At399.evaluate m 1152 reuse s).val
  let b := (Pointwise.FirstPanel.At404.evaluate m 1152 reuse a).val
  have add := PanelFirstRow.add rest reuse s 1152 (by decide) rotary latent
  have scale := PanelFirstRow.scale rest reuse a 1152 (by decide) add
  have ra := Pointwise.FirstPanel.At399.evaluate_trace m reuse s
  have rb := Pointwise.FirstPanel.At404.evaluate_trace m reuse a
  obtain ⟨c, rc, mask⟩ := Mask.execute rest reuse b
  have ready : First c "candidate_vmul_23" (fp scaledScore) := fun g =>
    (preserved (machine rest) "candidate_vmul_23" (g.val * 144) _
      (by cases reuse <;> decide +kernel) b c rc.ran).trans (scale g)
  let d := (Pointwise.FirstPanel.At421.evaluate m 1152 reuse c).val
  let e := (Pointwise.FirstPanel.At426.evaluate m 1152 reuse d).val
  let t := (Pointwise.FirstPanel.At437.evaluate m 1152 reuse e).val
  have rd := Pointwise.FirstPanel.At421.evaluate_trace m reuse c
  have re := Pointwise.FirstPanel.At426.evaluate_trace m reuse d
  have rt := Pointwise.FirstPanel.At437.evaluate_trace m reuse e
  have afterMask := PanelFirstRow.mask rest reuse c 1152 (by decide) mask ready
  have afterSoftmax := PanelFirstRow.softmax rest reuse d 1152 (by decide) afterMask
  have at421 := next 399 10 12 (next 399 5 5 ra rb) rc
  have at426 := next 399 22 5 at421 rd
  have at437 := next 399 27 11 at426 re
  exact ⟨t, next 399 38 5 at437 rt, PanelFirstRow.narrow rest reuse 1152 e (by decide) afterSoftmax⟩

#axiomsClean pack_and_score
#axiomsClean probabilities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FirstPanel
