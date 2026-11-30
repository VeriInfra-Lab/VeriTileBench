import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateSegment2Points
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateSegment3Points
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateSegment2Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateSegment3Matrices
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FirstCandidateValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLaterSegments

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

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
    ∃ t, Trace (model M) limits (((body shifted).drop 398).take 83) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment2Points.execute M shifted .packQueryRotary s
  obtain ⟨s2, r2⟩ := CandidateSegment2Points.execute M shifted .packKeyRotary s1
  obtain ⟨s3, r3⟩ := CandidateSegment2Matrices.Rotary.execute M shifted s2
  obtain ⟨s4, r4⟩ := CandidateSegment2Points.execute M shifted .packQueryLatent s3
  obtain ⟨s5, r5⟩ := CandidateSegment2Points.execute M shifted .packKeyLatent s4
  obtain ⟨s6, r6⟩ := CandidateSegment2Matrices.Latent.execute M shifted s5
  obtain ⟨s7, r7⟩ := CandidateSegment2Points.execute M shifted .add s6
  obtain ⟨s8, r8⟩ := CandidateSegment2Points.execute M shifted .scale s7
  obtain ⟨s9, r9⟩ := CandidateSegment2Points.execute M shifted .positions s8
  obtain ⟨s10, r10⟩ := CandidateSegment2Points.execute M shifted .relative s9
  obtain ⟨s11, r11⟩ := CandidateSegment2Points.execute M shifted .causal s10
  obtain ⟨s12, r12⟩ := CandidateSegment2Points.execute M shifted .mask s11
  obtain ⟨s13, r13⟩ := CandidateSegment2Points.execute M shifted .softmax s12
  obtain ⟨s14, r14⟩ := CandidateSegment2Points.execute M shifted .narrow s13
  obtain ⟨s15, r15⟩ := CandidateSegment2Matrices.Value.execute M shifted s14
  have traced2 := join_slices (code := body shifted) 398 5 5 r1 r2
  have traced3 := join_slices (code := body shifted) 398 10 4 traced2 r3
  have traced4 := join_slices (code := body shifted) 398 14 5 traced3 r4
  have traced5 := join_slices (code := body shifted) 398 19 5 traced4 r5
  have traced6 := join_slices (code := body shifted) 398 24 8 traced5 r6
  have traced7 := join_slices (code := body shifted) 398 32 5 traced6 r7
  have traced8 := join_slices (code := body shifted) 398 37 5 traced7 r8
  have traced9 := join_slices (code := body shifted) 398 42 4 traced8 r9
  have traced10 := join_slices (code := body shifted) 398 46 4 traced9 r10
  have traced11 := join_slices (code := body shifted) 398 50 4 traced10 r11
  have traced12 := join_slices (code := body shifted) 398 54 5 traced11 r12
  have traced13 := join_slices (code := body shifted) 398 59 11 traced12 r13
  have traced14 := join_slices (code := body shifted) 398 70 5 traced13 r14
  have traced15 := join_slices (code := body shifted) 398 75 8 traced14 r15
  exact ⟨s15, traced15⟩

#axiomsClean segment2

attribute [local irreducible] SourceLayout.candidateBody in
private theorem segment3 (M : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model M) limits (((body shifted).drop 481).take 83) s t := by
  obtain ⟨s1, r1⟩ := CandidateSegment3Points.execute M shifted .packQueryRotary s
  obtain ⟨s2, r2⟩ := CandidateSegment3Points.execute M shifted .packKeyRotary s1
  obtain ⟨s3, r3⟩ := CandidateSegment3Matrices.Rotary.execute M shifted s2
  obtain ⟨s4, r4⟩ := CandidateSegment3Points.execute M shifted .packQueryLatent s3
  obtain ⟨s5, r5⟩ := CandidateSegment3Points.execute M shifted .packKeyLatent s4
  obtain ⟨s6, r6⟩ := CandidateSegment3Matrices.Latent.execute M shifted s5
  obtain ⟨s7, r7⟩ := CandidateSegment3Points.execute M shifted .add s6
  obtain ⟨s8, r8⟩ := CandidateSegment3Points.execute M shifted .scale s7
  obtain ⟨s9, r9⟩ := CandidateSegment3Points.execute M shifted .positions s8
  obtain ⟨s10, r10⟩ := CandidateSegment3Points.execute M shifted .relative s9
  obtain ⟨s11, r11⟩ := CandidateSegment3Points.execute M shifted .causal s10
  obtain ⟨s12, r12⟩ := CandidateSegment3Points.execute M shifted .mask s11
  obtain ⟨s13, r13⟩ := CandidateSegment3Points.execute M shifted .softmax s12
  obtain ⟨s14, r14⟩ := CandidateSegment3Points.execute M shifted .narrow s13
  obtain ⟨s15, r15⟩ := CandidateSegment3Matrices.Value.execute M shifted s14
  have traced2 := join_slices (code := body shifted) 481 5 5 r1 r2
  have traced3 := join_slices (code := body shifted) 481 10 4 traced2 r3
  have traced4 := join_slices (code := body shifted) 481 14 5 traced3 r4
  have traced5 := join_slices (code := body shifted) 481 19 5 traced4 r5
  have traced6 := join_slices (code := body shifted) 481 24 8 traced5 r6
  have traced7 := join_slices (code := body shifted) 481 32 5 traced6 r7
  have traced8 := join_slices (code := body shifted) 481 37 5 traced7 r8
  have traced9 := join_slices (code := body shifted) 481 42 4 traced8 r9
  have traced10 := join_slices (code := body shifted) 481 46 4 traced9 r10
  have traced11 := join_slices (code := body shifted) 481 50 4 traced10 r11
  have traced12 := join_slices (code := body shifted) 481 54 5 traced11 r12
  have traced13 := join_slices (code := body shifted) 481 59 11 traced12 r13
  have traced14 := join_slices (code := body shifted) 481 70 5 traced13 r14
  have traced15 := join_slices (code := body shifted) 481 75 8 traced14 r15
  exact ⟨s15, traced15⟩

#axiomsClean segment3

attribute [local irreducible] SourceLayout.candidateBody in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (values : FirstCandidateValues.FirstValueRows s) :
    ∃ t, Trace (model M) limits ((body shifted).drop 398 |>.take 166) s t ∧
      FirstCandidateValues.FirstValueRows t := by
  obtain ⟨middle, first⟩ := segment2 M shifted s
  obtain ⟨t, last⟩ := segment3 M shifted middle
  have ran := join_slices (code := body shifted) 398 83 83 first last
  have readonly : (((body shifted).drop 398).take 166).all (avoids "candidate_vmm_4") = Bool.true := by
    cases shifted <;> decide +kernel
  exact ⟨t, ran, fun g lane =>
    (preserved (model M) "candidate_vmm_4" (g.val * 24576 + lane.val) _ readonly s t ran.ran).trans
      (values g lane)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateLaterSegments
