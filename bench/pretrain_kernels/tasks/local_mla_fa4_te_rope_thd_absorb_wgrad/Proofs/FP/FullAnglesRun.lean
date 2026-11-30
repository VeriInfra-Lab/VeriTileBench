import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullTrigWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FrequencyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAngleGather
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullAnglesRun

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

abbrev words (shifted : Bool) := fun i => fp (FullTrigWords.table shifted i)

abbrev gathered (shifted : Bool) := fun i => fp (FullTrigWords.table shifted (FullTrigWords.index i))

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) : Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

private theorem query_avoids_angles (shifted : Bool) :
    ((body shifted).drop 211 |>.take 5).all (avoids "candidate_vmul_18") = Bool.true := by
  cases shifted <;> decide +kernel

private theorem partition (shifted : Bool) :
    ((body shifted).drop 186).take 20 ++
      (SourceLayout.candidatePosition shifted ++ ((body shifted).drop 211).take 5) =
        ((body shifted).drop 186).take 30 := by
  cases shifted <;> rfl

attribute [local irreducible] CandidatePosition.evaluate CandidateAngleGather.evaluate
  SourceLayout.candidateBody in
theorem query (rest : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 186 |>.take 30) s t ∧
      MemoryAs t "candidate_vcat_5" 8192 (gathered shifted) ∧
      MemoryAs t "candidate_vmul_18" 2048 (words shifted) := by
  let m := TrigonometricProfile.primitive rest
  let restWithTrig := TrigonometricProfile.withSincos rest
  obtain ⟨a, freqRun, coeff⟩ := FrequencyRun.Candidate.execute restWithTrig shifted s
  let b := (CandidatePosition.evaluate m 2048 shifted a).val
  have angleRun : Trace (TrigonometricProfile.backend rest) limits (CandidatePosition.code 2048 shifted).surfaceBody a b :=
    ⟨(CandidatePosition.evaluate m 2048 shifted a).property,
      CandidatePosition.safe m 2048 shifted a limits (by decide +kernel) (by decide +kernel)⟩
  have angles := FullTrigWords.angle_words rest 2048 shifted a (by decide) coeff
  let t := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_5" b).val
  have gatherRaw : Trace (TrigonometricProfile.backend rest) limits
      (CandidateAngleGather.code 8192 "candidate_vcat_5").surfaceBody b t :=
    ⟨(CandidateAngleGather.evaluate m 8192 "candidate_vcat_5" b).property,
      CandidateAngleGather.safe m 8192 "candidate_vcat_5" b limits (by decide +kernel) (by decide +kernel)⟩
  have gather := pin gatherRaw (CandidateAngleGather.query_source shifted)
  have sequence := freqRun.concat ((pin angleRun (CandidatePosition.source shifted)).concat gather)
  refine ⟨t, pin sequence (partition shifted), ?_, ?_⟩
  · exact FullTrigWords.gather_words rest "candidate_vcat_5" b shifted angles
  · intro i live
    exact (preserved (TrigonometricProfile.backend rest) "candidate_vmul_18" i _
      (query_avoids_angles shifted) b t gather.ran).trans (angles i live)

attribute [local irreducible] CandidateAngleGather.evaluate SourceLayout.candidateBody in
theorem key (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (angles : MemoryAs s "candidate_vmul_18" 2048 (words shifted)) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 261 |>.take 5) s t ∧
      MemoryAs t "candidate_vcat_6" 8192 (gathered shifted) := by
  let m := TrigonometricProfile.primitive rest
  let names := CandidateAngleGather.keyNames
  let a := relabel names.symm s
  let t := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_6" a).val
  have src := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_6" a).property
  have safe := CandidateAngleGather.safe m 8192 "candidate_vcat_6" a limits
    (by decide +kernel) (by decide +kernel)
  obtain ⟨ran, checked⟩ := (CandidateAngleGather.key_source shifted).transfer
    (TrigonometricProfile.backend rest) limits s t src safe
  have input : MemoryAs a "candidate_vmul_18" 2048 (words shifted) :=
    fun i live => (relabel_mem names.symm s "candidate_vmul_18" i).trans (angles i live)
  have data := FullTrigWords.gather_words rest "candidate_vcat_6" a shifted input
  refine ⟨relabel names t, ⟨ran, checked⟩, ?_⟩
  intro i inside
  exact (relabel_mem names t "candidate_vcat_6" i).trans (data i inside)

#axiomsClean query_avoids_angles
#axiomsClean partition
#axiomsClean query
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullAnglesRun
