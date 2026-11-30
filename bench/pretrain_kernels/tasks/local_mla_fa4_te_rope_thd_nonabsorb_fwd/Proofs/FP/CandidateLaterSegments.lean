import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateSegment2Points
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateSegment3Points
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateSegment2Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateSegment3Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateLaterSegments

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

private theorem join_slices {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (start span next : Nat)
    (first : Trace M limits ((code.drop start).take span) s t)
    (later : Trace M limits ((code.drop (start + span)).take next) t u) :
    Trace M limits ((code.drop start).take (span + next)) s u := by
  apply pin (first.concat later)
  rw [List.take_add, List.drop_drop]

#axiomsClean join_slices

attribute [local irreducible] SourceLayout.candidateBody in
private theorem segment2 (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((body shifted).drop 385 |>.take 56) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment2Points.execute M shifted .packQuery s
  obtain ⟨s2, r2⟩ := CandidateSegment2Points.execute M shifted .packKey s1
  obtain ⟨s3, r3⟩ := CandidateSegment2Matrices.Score.execute M shifted s2
  obtain ⟨s4, r4⟩ := CandidateSegment2Points.execute M shifted .scale s3
  obtain ⟨s5, r5⟩ := CandidateSegment2Points.execute M shifted .positions s4
  obtain ⟨s6, r6⟩ := CandidateSegment2Points.execute M shifted .relative s5
  obtain ⟨s7, r7⟩ := CandidateSegment2Points.execute M shifted .causal s6
  obtain ⟨s8, r8⟩ := CandidateSegment2Points.execute M shifted .mask s7
  obtain ⟨s9, r9⟩ := CandidateSegment2Points.execute M shifted .softmax s8
  obtain ⟨s10, r10⟩ := CandidateSegment2Points.execute M shifted .narrow s9
  obtain ⟨s11, r11⟩ := CandidateSegment2Matrices.Value.execute M shifted s10
  have through2 := join_slices (code := body shifted) 385 5 5 r1 r2
  have through3 := join_slices (code := body shifted) 385 10 4 through2 r3
  have through4 := join_slices (code := body shifted) 385 14 5 through3 r4
  have through5 := join_slices (code := body shifted) 385 19 4 through4 r5
  have through6 := join_slices (code := body shifted) 385 23 4 through5 r6
  have through7 := join_slices (code := body shifted) 385 27 4 through6 r7
  have through8 := join_slices (code := body shifted) 385 31 5 through7 r8
  have through9 := join_slices (code := body shifted) 385 36 11 through8 r9
  have through10 := join_slices (code := body shifted) 385 47 5 through9 r10
  have through11 := join_slices (code := body shifted) 385 52 4 through10 r11
  exact ⟨s11, through11⟩

#axiomsClean segment2

attribute [local irreducible] SourceLayout.candidateBody in
private theorem segment3 (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits ((body shifted).drop 441 |>.take 56) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment3Points.execute M shifted .packQuery s
  obtain ⟨s2, r2⟩ := CandidateSegment3Points.execute M shifted .packKey s1
  obtain ⟨s3, r3⟩ := CandidateSegment3Matrices.Score.execute M shifted s2
  obtain ⟨s4, r4⟩ := CandidateSegment3Points.execute M shifted .scale s3
  obtain ⟨s5, r5⟩ := CandidateSegment3Points.execute M shifted .positions s4
  obtain ⟨s6, r6⟩ := CandidateSegment3Points.execute M shifted .relative s5
  obtain ⟨s7, r7⟩ := CandidateSegment3Points.execute M shifted .causal s6
  obtain ⟨s8, r8⟩ := CandidateSegment3Points.execute M shifted .mask s7
  obtain ⟨s9, r9⟩ := CandidateSegment3Points.execute M shifted .softmax s8
  obtain ⟨s10, r10⟩ := CandidateSegment3Points.execute M shifted .narrow s9
  obtain ⟨s11, r11⟩ := CandidateSegment3Matrices.Value.execute M shifted s10
  have through2 := join_slices (code := body shifted) 441 5 5 r1 r2
  have through3 := join_slices (code := body shifted) 441 10 4 through2 r3
  have through4 := join_slices (code := body shifted) 441 14 5 through3 r4
  have through5 := join_slices (code := body shifted) 441 19 4 through4 r5
  have through6 := join_slices (code := body shifted) 441 23 4 through5 r6
  have through7 := join_slices (code := body shifted) 441 27 4 through6 r7
  have through8 := join_slices (code := body shifted) 441 31 5 through7 r8
  have through9 := join_slices (code := body shifted) 441 36 11 through8 r9
  have through10 := join_slices (code := body shifted) 441 47 5 through9 r10
  have through11 := join_slices (code := body shifted) 441 52 4 through10 r11
  exact ⟨s11, through11⟩

#axiomsClean segment3

theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (zero : FirstValues.ZeroRows s) :
    ∃ t, Trace (model M) limits ((body shifted).drop 385 |>.take 112) s t ∧
      FirstValues.ZeroRows t := by
  obtain ⟨u, middle⟩ := segment2 M shifted s
  obtain ⟨t, last⟩ := segment3 M shifted u
  have ran := join_slices (code := body shifted) 385 56 56 middle last
  have stable : (((body shifted).drop 385).take 112).all (avoids "candidate_vbmm_5") = Bool.true := by
    cases shifted <;> decide +kernel
  exact ⟨t, ran, fun g i =>
    (preserved (model M) "candidate_vbmm_5" (g.val * 6144 + i.val) _ stable s t ran.ran).trans (zero g i)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateLaterSegments
