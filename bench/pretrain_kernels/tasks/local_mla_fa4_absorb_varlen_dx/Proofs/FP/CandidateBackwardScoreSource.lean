import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateBackwardZeroCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardScoreSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open CandidateScoreWiden (Segment)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8500000
attribute [local irreducible] Transfers

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (pos count : Nat) := (body.drop pos).take count

private def regions : Segment → List (RegionName × RegionName)
  | .first => [
    ("candidate_vadd_12", "candidate_vadd_15"),
    ("candidate_vadd_15", "candidate_vadd_12"),
    ("candidate_vbmm_13", "candidate_vbmm_7"),
    ("candidate_vbmm_7", "candidate_vbmm_13"),
    ("candidate_vgt_3", "candidate_vgt_6"),
    ("candidate_vgt_6", "candidate_vgt_3"),
    ("candidate_vmasked_fill_3", "candidate_vmasked_fill_6"),
    ("candidate_vmasked_fill_6", "candidate_vmasked_fill_3"),
    ("candidate_vmul_24", "candidate_vmul_27"),
    ("candidate_vmul_27", "candidate_vmul_24"),
    ("candidate_vsub_12", "candidate_vsub_9"),
    ("candidate_vsub_9", "candidate_vsub_12"),
    ("candidate_vto_copy_37", "candidate_vto_copy_46"),
    ("candidate_vto_copy_38", "candidate_vto_copy_47"),
    ("candidate_vto_copy_46", "candidate_vto_copy_37"),
    ("candidate_vto_copy_47", "candidate_vto_copy_38")]
  | .middle => [
    ("candidate_vadd_13", "candidate_vadd_16"),
    ("candidate_vadd_16", "candidate_vadd_13"),
    ("candidate_vbmm_18", "candidate_vbmm_9"),
    ("candidate_vbmm_9", "candidate_vbmm_18"),
    ("candidate_vgt_4", "candidate_vgt_7"),
    ("candidate_vgt_7", "candidate_vgt_4"),
    ("candidate_vmasked_fill_4", "candidate_vmasked_fill_7"),
    ("candidate_vmasked_fill_7", "candidate_vmasked_fill_4"),
    ("candidate_vmul_25", "candidate_vmul_32"),
    ("candidate_vmul_32", "candidate_vmul_25"),
    ("candidate_vsub_10", "candidate_vsub_15"),
    ("candidate_vsub_15", "candidate_vsub_10"),
    ("candidate_vto_copy_40", "candidate_vto_copy_54"),
    ("candidate_vto_copy_41", "candidate_vto_copy_55"),
    ("candidate_vto_copy_54", "candidate_vto_copy_40"),
    ("candidate_vto_copy_55", "candidate_vto_copy_41")]
  | .last => [
    ("candidate_vadd_14", "candidate_vadd_17"),
    ("candidate_vadd_17", "candidate_vadd_14"),
    ("candidate_vbmm_11", "candidate_vbmm_23"),
    ("candidate_vbmm_23", "candidate_vbmm_11"),
    ("candidate_vgt_5", "candidate_vgt_8"),
    ("candidate_vgt_8", "candidate_vgt_5"),
    ("candidate_vmasked_fill_5", "candidate_vmasked_fill_8"),
    ("candidate_vmasked_fill_8", "candidate_vmasked_fill_5"),
    ("candidate_vmul_26", "candidate_vmul_37"),
    ("candidate_vmul_37", "candidate_vmul_26"),
    ("candidate_vsub_11", "candidate_vsub_18"),
    ("candidate_vsub_18", "candidate_vsub_11"),
    ("candidate_vto_copy_43", "candidate_vto_copy_62"),
    ("candidate_vto_copy_44", "candidate_vto_copy_63"),
    ("candidate_vto_copy_62", "candidate_vto_copy_43"),
    ("candidate_vto_copy_63", "candidate_vto_copy_44")]
private def registers : Segment → List (RegName × RegName)
  | .first => [
    ("r105_value", "r67_value"),
    ("r105_z", "r67_z"),
    ("r106_value", "r68_value"),
    ("r106_z", "r68_z"),
    ("r110_col", "r69_col"),
    ("r110_group", "r69_group"),
    ("r110_lane", "r69_lane"),
    ("r110_left", "r69_left"),
    ("r110_right", "r69_right"),
    ("r110_row", "r69_row"),
    ("r110_value", "r69_value"),
    ("r111_value", "r70_value"),
    ("r111_z", "r70_z"),
    ("r112_value", "r71_value"),
    ("r112_z", "r71_z"),
    ("r113_value", "r72_value"),
    ("r113_z", "r72_z"),
    ("r114_value", "r73_value"),
    ("r114_z", "r73_z"),
    ("r115_value", "r74_value"),
    ("r115_z", "r74_z"),
    ("r67_value", "r105_value"),
    ("r67_z", "r105_z"),
    ("r68_value", "r106_value"),
    ("r68_z", "r106_z"),
    ("r69_col", "r110_col"),
    ("r69_group", "r110_group"),
    ("r69_lane", "r110_lane"),
    ("r69_left", "r110_left"),
    ("r69_right", "r110_right"),
    ("r69_row", "r110_row"),
    ("r69_value", "r110_value"),
    ("r70_value", "r111_value"),
    ("r70_z", "r111_z"),
    ("r71_value", "r112_value"),
    ("r71_z", "r112_z"),
    ("r72_value", "r113_value"),
    ("r72_z", "r113_z"),
    ("r73_value", "r114_value"),
    ("r73_z", "r114_z"),
    ("r74_value", "r115_value"),
    ("r74_z", "r115_z")]
  | .middle => [
    ("r131_value", "r79_value"),
    ("r131_z", "r79_z"),
    ("r132_value", "r80_value"),
    ("r132_z", "r80_z"),
    ("r136_col", "r81_col"),
    ("r136_group", "r81_group"),
    ("r136_lane", "r81_lane"),
    ("r136_left", "r81_left"),
    ("r136_right", "r81_right"),
    ("r136_row", "r81_row"),
    ("r136_value", "r81_value"),
    ("r137_value", "r82_value"),
    ("r137_z", "r82_z"),
    ("r138_value", "r83_value"),
    ("r138_z", "r83_z"),
    ("r139_value", "r84_value"),
    ("r139_z", "r84_z"),
    ("r140_value", "r85_value"),
    ("r140_z", "r85_z"),
    ("r141_value", "r86_value"),
    ("r141_z", "r86_z"),
    ("r79_value", "r131_value"),
    ("r79_z", "r131_z"),
    ("r80_value", "r132_value"),
    ("r80_z", "r132_z"),
    ("r81_col", "r136_col"),
    ("r81_group", "r136_group"),
    ("r81_lane", "r136_lane"),
    ("r81_left", "r136_left"),
    ("r81_right", "r136_right"),
    ("r81_row", "r136_row"),
    ("r81_value", "r136_value"),
    ("r82_value", "r137_value"),
    ("r82_z", "r137_z"),
    ("r83_value", "r138_value"),
    ("r83_z", "r138_z"),
    ("r84_value", "r139_value"),
    ("r84_z", "r139_z"),
    ("r85_value", "r140_value"),
    ("r85_z", "r140_z"),
    ("r86_value", "r141_value"),
    ("r86_z", "r141_z")]
  | .last => [
    ("r157_value", "r91_value"),
    ("r157_z", "r91_z"),
    ("r158_value", "r92_value"),
    ("r158_z", "r92_z"),
    ("r162_col", "r93_col"),
    ("r162_group", "r93_group"),
    ("r162_lane", "r93_lane"),
    ("r162_left", "r93_left"),
    ("r162_right", "r93_right"),
    ("r162_row", "r93_row"),
    ("r162_value", "r93_value"),
    ("r163_value", "r94_value"),
    ("r163_z", "r94_z"),
    ("r164_value", "r95_value"),
    ("r164_z", "r95_z"),
    ("r165_value", "r96_value"),
    ("r165_z", "r96_z"),
    ("r166_value", "r97_value"),
    ("r166_z", "r97_z"),
    ("r167_value", "r98_value"),
    ("r167_z", "r98_z"),
    ("r91_value", "r157_value"),
    ("r91_z", "r157_z"),
    ("r92_value", "r158_value"),
    ("r92_z", "r158_z"),
    ("r93_col", "r162_col"),
    ("r93_group", "r162_group"),
    ("r93_lane", "r162_lane"),
    ("r93_left", "r162_left"),
    ("r93_right", "r162_right"),
    ("r93_row", "r162_row"),
    ("r93_value", "r162_value"),
    ("r94_value", "r163_value"),
    ("r94_z", "r163_z"),
    ("r95_value", "r164_value"),
    ("r95_z", "r164_z"),
    ("r96_value", "r165_value"),
    ("r96_z", "r165_z"),
    ("r97_value", "r166_value"),
    ("r97_z", "r166_z"),
    ("r98_value", "r167_value"),
    ("r98_z", "r167_z")]
private theorem join {M : Renaming} {a b c d : List ComputeStmt}
    (front : ProgramCorrespondence M a b) (tail : ProgramCorrespondence M c d) :
    ProgramCorrespondence M (a ++ c) (b ++ d) := by
  induction front with
  | empty => exact tail
  | cons h _ ih => exact .cons h ih


def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (registers seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (regions seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)⟩

private def touched : Segment → List RegionName
  | .first => ["candidate_vadd_12", "candidate_vbmm_7", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_3", "candidate_vmasked_fill_3", "candidate_vmul_24", "candidate_vsub_9", "candidate_vto_copy_37", "candidate_vto_copy_38"]
  | .middle => ["candidate_vadd_13", "candidate_vbmm_9", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_4", "candidate_vmasked_fill_4", "candidate_vmul_25", "candidate_vsub_10", "candidate_vto_copy_40", "candidate_vto_copy_41"]
  | .last => ["candidate_vadd_14", "candidate_vbmm_11", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_5", "candidate_vmasked_fill_5", "candidate_vmul_26", "candidate_vsub_11", "candidate_vto_copy_43", "candidate_vto_copy_44"]

private theorem capacity (seg : Segment) (r : RegionName) (member : r ∈ touched seg) :
    limits r = sourceBounds (names seg) limits r := by
  have checked : (touched seg).all (fun x => decide (limits x = sourceBounds (names seg) limits x)) =
      Bool.true := by cases seg <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked _ member)

private abbrev oldOffset := CandidateScoreWiden.offset
private abbrev newOffset := CandidateBackwardZeroCasts.offset
abbrev WidenChunk (seg : Segment) := slice (newOffset seg) 10
abbrev ScoreChunk (seg : Segment) := slice (newOffset seg + 25) 26

private theorem widenSource0 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 0) 5) (slice (newOffset seg + 0) 5) := by
  cases seg <;> prove_gradient_correspondence

private theorem widenCapacity0 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 0) 5) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem widenSource1 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 5) 5) (slice (newOffset seg + 5) 5) := by
  cases seg <;> prove_gradient_correspondence

private theorem widenCapacity1 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 5) 5) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem widenLayoutBefore (seg : Segment) :
    slice (oldOffset seg + 0) 5 ++ (slice (oldOffset seg + 5) 5) = CandidateSegmentLogits.WidenChunk seg := by cases seg <;> rfl

private theorem widenLayoutAfter (seg : Segment) :
    slice (newOffset seg + 0) 5 ++ (slice (newOffset seg + 5) 5) = WidenChunk seg := by cases seg <;> rfl

private theorem widenBinding (seg : Segment) :
    ProgramCorrespondence (names seg) (CandidateSegmentLogits.WidenChunk seg) (WidenChunk seg) := by
  rw [← widenLayoutBefore, ← widenLayoutAfter]
  exact join (widenSource0 seg) (widenSource1 seg)

private theorem widenBounds (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (CandidateSegmentLogits.WidenChunk seg) := by
  rw [← widenLayoutBefore]
  exact append (widenCapacity0 seg A) (widenCapacity1 seg A)

attribute [local irreducible] relabel Kernels.candidate in
theorem widen (A : Algebra Word) (seg : Segment) (s t : State Word)
    (ran : Trace A limits (CandidateSegmentLogits.WidenChunk seg) (relabel (names seg).symm s) t) :
    Trace A limits (WidenChunk seg) s (relabel (names seg) t) :=
  (widenBinding seg).transfer_trace A limits s t ran.ran
    (trace A limits (sourceBounds (names seg) limits) _ (widenBounds seg A) _ ran.safe)

#axiomsClean widenBinding
#axiomsClean widenBounds
#axiomsClean widen

private theorem scoreSource0 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 10) 4) (slice (newOffset seg + 25) 4) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity0 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 10) 4) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreSource1 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 14) 5) (slice (newOffset seg + 29) 5) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity1 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 14) 5) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreSource2 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 19) 4) (slice (newOffset seg + 34) 4) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity2 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 19) 4) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreSource3 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 23) 4) (slice (newOffset seg + 38) 4) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity3 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 23) 4) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreSource4 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 27) 4) (slice (newOffset seg + 42) 4) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity4 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 27) 4) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreSource5 (seg : Segment) :
    ProgramCorrespondence (names seg) (slice (oldOffset seg + 31) 5) (slice (newOffset seg + 46) 5) := by
  cases seg <;> prove_gradient_correspondence

private theorem scoreCapacity5 (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (slice (oldOffset seg + 31) 5) := by
  have atPort := capacity seg
  cases seg <;> prove_bound_transfer atPort

private theorem scoreLayoutBefore (seg : Segment) :
    slice (oldOffset seg + 10) 4 ++ (slice (oldOffset seg + 14) 5 ++ (slice (oldOffset seg + 19) 4 ++ (slice (oldOffset seg + 23) 4 ++ (slice (oldOffset seg + 27) 4 ++ (slice (oldOffset seg + 31) 5))))) = CandidateSegmentLogits.ScoreChunk seg := by cases seg <;> rfl

private theorem scoreLayoutAfter (seg : Segment) :
    slice (newOffset seg + 25) 4 ++ (slice (newOffset seg + 29) 5 ++ (slice (newOffset seg + 34) 4 ++ (slice (newOffset seg + 38) 4 ++ (slice (newOffset seg + 42) 4 ++ (slice (newOffset seg + 46) 5))))) = ScoreChunk seg := by cases seg <;> rfl

private theorem scoreBinding (seg : Segment) :
    ProgramCorrespondence (names seg) (CandidateSegmentLogits.ScoreChunk seg) (ScoreChunk seg) := by
  rw [← scoreLayoutBefore, ← scoreLayoutAfter]
  exact join (scoreSource0 seg) (join (scoreSource1 seg) (join (scoreSource2 seg) (join (scoreSource3 seg) (join (scoreSource4 seg) (scoreSource5 seg)))))

private theorem scoreBounds (seg : Segment) (A : Algebra Word) :
    Transfers A limits (sourceBounds (names seg) limits) (CandidateSegmentLogits.ScoreChunk seg) := by
  rw [← scoreLayoutBefore]
  exact append (scoreCapacity0 seg A) (append (scoreCapacity1 seg A) (append (scoreCapacity2 seg A) (append (scoreCapacity3 seg A) (append (scoreCapacity4 seg A) (scoreCapacity5 seg A)))))

attribute [local irreducible] relabel Kernels.candidate in
theorem score (A : Algebra Word) (seg : Segment) (s t : State Word)
    (ran : Trace A limits (CandidateSegmentLogits.ScoreChunk seg) (relabel (names seg).symm s) t) :
    Trace A limits (ScoreChunk seg) s (relabel (names seg) t) :=
  (scoreBinding seg).transfer_trace A limits s t ran.ran
    (trace A limits (sourceBounds (names seg) limits) _ (scoreBounds seg A) _ ran.safe)

#axiomsClean scoreBinding
#axiomsClean scoreBounds
#axiomsClean score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardScoreSource
