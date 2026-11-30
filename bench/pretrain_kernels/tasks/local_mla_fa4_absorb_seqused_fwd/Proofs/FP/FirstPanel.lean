import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelPacking
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At909
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At914
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At928
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At941
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At946
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At951
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At959
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At963
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At968
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At979
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At905
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At919
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At933
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FirstPanel

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)

open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open PanelFirstRow (First FirstRow weight16)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

private theorem next {M : Algebra Word} {s t u : State Word} (start len after : Nat)
    (a : Trace M BufferBounds.bounds (slice Kernels.candidate.surfaceBody start len) s t)
    (b : Trace M BufferBounds.bounds (slice Kernels.candidate.surfaceBody (start+len) after) t u) :
    Trace M BufferBounds.bounds (slice Kernels.candidate.surfaceBody start (len+after)) s u := by
  apply pin (a.concat b)
  unfold slice
  rw [List.take_add, List.drop_drop]

theorem pack_and_score (rest : Algebra Word) (s : State Word)
    (input : ProjectedRun.Result "candidate_" s)
    (query : ZeroMemory s "candidate_vcat_5" 147456)
    (latent : CandidatePackedKey.Latent s)
    (rotary : CandidatePackedKey.Rotary s) :
    ∃ t, Trace (machine rest) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 905 36) s t ∧
      First t "candidate_vbmm_19" (fp zero32) ∧ First t "candidate_vmm_15" (fp scoreWord) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  obtain ⟨a, runA, absorption, frame⟩ := PanelSafety.Matrix.At905.At905.execute_formed m s input.query input.keyHeads
  have queryA : ZeroMemory a "candidate_vcat_5" 147456 := by
    intro i hi
    obtain ⟨sign, word⟩ := query i hi
    exact ⟨sign, (frame _ i (Or.inl (by decide))).trans word⟩
  let b := (PanelSafety.Pointwise.At909.At909.evaluate m 16384 a).val
  let c := (PanelSafety.Pointwise.At914.At914.evaluate m 2048 b).val
  have rb := PanelSafety.Pointwise.At909.At909.evaluate_trace m a
  have rc := PanelSafety.Pointwise.At914.At914.evaluate_trace m b
  have rotaryB : CandidatePackedKey.Rotary b := by
    intro i hi lane
    obtain ⟨sign, word⟩ := rotary i hi lane
    exact ⟨sign, (preserved (machine rest) "candidate_vcat_7" i _
      (by decide +kernel) s b (next 905 4 5 runA rb).ran).trans word⟩
  have zeroB := PanelPacking.query_rotation rest 16384 a (by decide) queryA
  have zeroC := PanelPacking.key_rotation rest 2048 b (by decide) rotaryB
  have zeroQueryC : PanelSafety.Matrix.At919.At919.QueryOrigin c := by
    intro g i
    obtain ⟨sign, word⟩ := zeroB g i
    exact ⟨sign, (preserved (machine rest) "candidate_vto_copy_52" (g.val * 2048 + i.val) _
      (by decide +kernel) b c rc.ran).trans word⟩
  obtain ⟨d, rd, scores, _⟩ := PanelSafety.Matrix.At919.At919.execute_scored m c zeroQueryC zeroC
  let e := (PanelSafety.Pointwise.At923.At923.evaluate m 131072 d).val
  let f := (PanelSafety.Pointwise.At928.At928.evaluate m 16384 e).val
  have re := PanelSafety.Pointwise.At923.At923.evaluate_trace m d
  have rf := PanelSafety.Pointwise.At928.At928.evaluate_trace m e
  have throughRotary := next 905 14 4 (next 905 9 5 (next 905 4 5 runA rb) rc) rd
  have throughPackQ := next 905 18 5 throughRotary re
  have absorptionD := keep (next 909 10 4 (next 909 5 5 rb rc) rd)
    (by decide +kernel) absorption
  have queryWordsE := PanelPacking.query_latent rest 131072 d (by decide) absorptionD
  have latentE : CandidatePackedKey.Latent e := fun i hi lane =>
    (preserved (machine rest) "candidate_vcat_7" i _ (by decide +kernel) s e
      throughPackQ.ran).trans (latent i hi lane)
  have keyWordsF := PanelPacking.key_latent rest 16384 e (by decide) latentE
  obtain ⟨t, rt, logits⟩ := PanelSafety.Matrix.At933.At933.execute_scored m f
    (keep rf (by decide +kernel) queryWordsE) keyWordsF
  have logitsTail := next 923 10 8 (next 923 5 5 re rf) rt
  refine ⟨t, next 905 28 8 (next 905 23 5 throughPackQ rf) rt, ?_, ?_⟩
  · intro g
    exact (preserved (machine rest) "candidate_vbmm_19" (g.val * 1024) _ (by decide +kernel)
      d t logitsTail.ran).trans (scores g)
  · intro g
    have hi := g.isLt
    exact logits (g.val * 1024) (by omega)

namespace Mask



private theorem position_offsets (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 0 < n) :
    (PanelSafety.Pointwise.At951.At951.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vadd_19" 0 =
      Cell.mk .int 32 := by
  simp only [PanelSafety.Pointwise.At951.At951.evaluate]
  erw [dense_at n "candidate_vadd_19" _ _ 0 inside]
  rfl

private theorem relative_positions (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 0 < n) (offset : s.mem "candidate_vadd_19" 0 = Cell.mk .int 32) :
    (PanelSafety.Pointwise.At955.At955.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vsub_21" 0 =
      Cell.mk .int 0 := by
  simp only [PanelSafety.Pointwise.At955.At955.evaluate]
  erw [dense_at n "candidate_vsub_21" _ _ 0 inside]
  erw [offset, Cell.read_same]
  rfl

private theorem first_mask (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 32 ≤ n) (relative : s.mem "candidate_vsub_21" 0 = Cell.mk .int 0) :
    ∀ i : Fin 32, (PanelSafety.Pointwise.At959.At959.evaluate (local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest) n s).val.mem "candidate_vgt_6" i.val =
      predicate (decide (i.val ≠ 0)) := by
  intro i
  have quot : i.val / 32 % 32 = 0 := by omega
  have rem : i.val % 32 = i.val := Nat.mod_eq_of_lt i.isLt
  simp only [PanelSafety.Pointwise.At959.At959.evaluate]
  erw [dense_at n "candidate_vgt_6" _ _ i.val (i.isLt.trans_le inside)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, numericLt, integralMod, integralFloorDiv,
    ofFloat, toFloat, quot, rem]
  erw [relative, Cell.read_same]
  have hi := i.isLt
  change Cell.mk .bool (decide (0 < (i.val : Int) % 32)) = Cell.mk .bool (decide (i.val ≠ 0))
  apply congrArg (Cell.mk .bool)
  apply Bool.decide_congr
  omega

theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (machine rest) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 951 12) s t ∧
      ∀ i : Fin 32, t.mem "candidate_vgt_6" i.val = predicate (decide (i.val ≠ 0)) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  let a := (PanelSafety.Pointwise.At951.At951.evaluate m 32 s).val
  let b := (PanelSafety.Pointwise.At955.At955.evaluate m 32 a).val
  let t := (PanelSafety.Pointwise.At959.At959.evaluate m 1024 b).val
  exact ⟨t, next 951 8 4 (next 951 4 4 (PanelSafety.Pointwise.At951.At951.evaluate_trace m s) (PanelSafety.Pointwise.At955.At955.evaluate_trace m a))
    (PanelSafety.Pointwise.At959.At959.evaluate_trace m b),
    first_mask rest 1024 b (by decide) (relative_positions rest 32 a (by decide)
      (position_offsets rest 32 s (by decide)))⟩

#axiomsClean execute
end Mask

theorem probabilities_from_score (rest : Algebra Word) (a : State Word)
    (add : First a "candidate_vadd_18" (fp scoreWord)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 946 38) a t ∧
      FirstRow t "candidate_vto_copy_56" 8 (fun j => bf (weight16 j)) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  let b := (PanelSafety.Pointwise.At946.At946.evaluate m 8192 a).val
  have scale := PanelFirstRow.scale rest a 8192 (by decide) add
  have rb := PanelSafety.Pointwise.At946.At946.evaluate_trace m a
  obtain ⟨c, rc, mask⟩ := Mask.execute rest b
  have ready : First c "candidate_vmul_27" (fp scaledScore) := fun g =>
    (preserved (machine rest) "candidate_vmul_27" (g.val * 1024) _
      (by decide +kernel) b c rc.ran).trans (scale g)
  let d := (PanelSafety.Pointwise.At963.At963.evaluate m 8192 c).val
  let e := (PanelSafety.Pointwise.At968.At968.evaluate m 8192 d).val
  let t := (PanelSafety.Pointwise.At979.At979.evaluate m 8192 e).val
  have rd := PanelSafety.Pointwise.At963.At963.evaluate_trace m c
  have re := PanelSafety.Pointwise.At968.At968.evaluate_trace m d
  have rt := PanelSafety.Pointwise.At979.At979.evaluate_trace m e
  have afterMask := PanelFirstRow.mask rest c 8192 (by decide) mask ready
  have afterSoftmax := PanelFirstRow.softmax rest d 8192 (by decide) afterMask
  have at421 := next 946 5 12 rb rc
  have at426 := next 946 17 5 at421 rd
  have at437 := next 946 22 11 at426 re
  exact ⟨t, next 946 33 5 at437 rt, PanelFirstRow.narrow rest 8192 e (by decide) afterSoftmax⟩

#axiomsClean probabilities_from_score

theorem probabilities (rest : Algebra Word) (s : State Word)
    (rotary : First s "candidate_vbmm_19" (fp zero32)) (latent : First s "candidate_vmm_15" (fp scoreWord)) :
    ∃ t, Trace (machine rest) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 941 43) s t ∧
      FirstRow t "candidate_vto_copy_56" 8 (fun j => bf (weight16 j)) := by
  let m := local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords.base rest
  let a := (PanelSafety.Pointwise.At941.At941.evaluate m 8192 s).val
  have ra := PanelSafety.Pointwise.At941.At941.evaluate_trace m s
  obtain ⟨t,run,values⟩ := probabilities_from_score rest a (PanelFirstRow.add rest s 8192 (by decide) rotary latent)
  exact ⟨t,next 941 5 38 ra run,values⟩

#axiomsClean pack_and_score
#axiomsClean probabilities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FirstPanel
