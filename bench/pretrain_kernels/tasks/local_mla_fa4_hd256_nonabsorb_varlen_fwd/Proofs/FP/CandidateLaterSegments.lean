import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateSegment2Points
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateSegment3Points
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateSegment2Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateSegment3Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateLaterSegments

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev body := Kernels.candidate.surfaceBody

private theorem join_slices {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (start span next : Nat)
    (first : Trace M limits ((code.drop start).take span) s t)
    (later : Trace M limits ((code.drop (start + span)).take next) t u) :
    Trace M limits ((code.drop start).take (span + next)) s u := by
  apply pin (first.concat later)
  rw [List.take_add, List.drop_drop]

#axiomsClean join_slices

private theorem segment2 (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((body).drop 394 |>.take 56) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment2Points.execute M .packQuery s
  obtain ⟨s2, r2⟩ := CandidateSegment2Points.execute M .packKey s1
  obtain ⟨s3, r3⟩ := CandidateSegment2Matrices.Score.execute M s2
  obtain ⟨s4, r4⟩ := CandidateSegment2Points.execute M .scale s3
  obtain ⟨s5, r5⟩ := CandidateSegment2Points.execute M .positions s4
  obtain ⟨s6, r6⟩ := CandidateSegment2Points.execute M .relative s5
  obtain ⟨s7, r7⟩ := CandidateSegment2Points.execute M .causal s6
  obtain ⟨s8, r8⟩ := CandidateSegment2Points.execute M .mask s7
  obtain ⟨s9, r9⟩ := CandidateSegment2Points.execute M .softmax s8
  obtain ⟨s10, r10⟩ := CandidateSegment2Points.execute M .narrow s9
  obtain ⟨s11, r11⟩ := CandidateSegment2Matrices.Value.execute M s10
  have through2 := join_slices (code := body) 394 5 5 r1 r2
  have through3 := join_slices (code := body) 394 10 4 through2 r3
  have through4 := join_slices (code := body) 394 14 5 through3 r4
  have through5 := join_slices (code := body) 394 19 4 through4 r5
  have through6 := join_slices (code := body) 394 23 4 through5 r6
  have through7 := join_slices (code := body) 394 27 4 through6 r7
  have through8 := join_slices (code := body) 394 31 5 through7 r8
  have through9 := join_slices (code := body) 394 36 11 through8 r9
  have through10 := join_slices (code := body) 394 47 5 through9 r10
  have through11 := join_slices (code := body) 394 52 4 through10 r11
  exact ⟨s11, through11⟩

#axiomsClean segment2

private theorem segment3 (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits ((body).drop 450 |>.take 56) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment3Points.execute M .packQuery s
  obtain ⟨s2, r2⟩ := CandidateSegment3Points.execute M .packKey s1
  obtain ⟨s3, r3⟩ := CandidateSegment3Matrices.Score.execute M s2
  obtain ⟨s4, r4⟩ := CandidateSegment3Points.execute M .scale s3
  obtain ⟨s5, r5⟩ := CandidateSegment3Points.execute M .positions s4
  obtain ⟨s6, r6⟩ := CandidateSegment3Points.execute M .relative s5
  obtain ⟨s7, r7⟩ := CandidateSegment3Points.execute M .causal s6
  obtain ⟨s8, r8⟩ := CandidateSegment3Points.execute M .mask s7
  obtain ⟨s9, r9⟩ := CandidateSegment3Points.execute M .softmax s8
  obtain ⟨s10, r10⟩ := CandidateSegment3Points.execute M .narrow s9
  obtain ⟨s11, r11⟩ := CandidateSegment3Matrices.Value.execute M s10
  have through2 := join_slices (code := body) 450 5 5 r1 r2
  have through3 := join_slices (code := body) 450 10 4 through2 r3
  have through4 := join_slices (code := body) 450 14 5 through3 r4
  have through5 := join_slices (code := body) 450 19 4 through4 r5
  have through6 := join_slices (code := body) 450 23 4 through5 r6
  have through7 := join_slices (code := body) 450 27 4 through6 r7
  have through8 := join_slices (code := body) 450 31 5 through7 r8
  have through9 := join_slices (code := body) 450 36 11 through8 r9
  have through10 := join_slices (code := body) 450 47 5 through9 r10
  have through11 := join_slices (code := body) 450 52 4 through10 r11
  exact ⟨s11, through11⟩

#axiomsClean segment3

theorem execute (M : Algebra Word) (s : State Word)
    (zero : FirstValues.ZeroRows s) :
    ∃ t, Trace (model M) limits ((body).drop 394 |>.take 112) s t ∧
      FirstValues.ZeroRows t := by
  obtain ⟨u, middle⟩ := segment2 M s
  obtain ⟨t, last⟩ := segment3 M u
  have ran := join_slices (code := body) 394 56 56 middle last
  have stable : (((body).drop 394).take 112).all (avoids "candidate_vbmm_3") = Bool.true := by
    decide +kernel
  exact ⟨t, ran, fun g i =>
    (preserved (model M) "candidate_vbmm_3" (g.val * 12288 + i.val) _ stable s t ran.ran).trans (zero g i)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateLaterSegments
