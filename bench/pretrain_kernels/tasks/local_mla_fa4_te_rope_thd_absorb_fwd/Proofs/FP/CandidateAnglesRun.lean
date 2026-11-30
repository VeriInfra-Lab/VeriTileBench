import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FrequencyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAngleGather
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAnglesRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

def firstRow (shifted : Bool) (i : Nat) : FP.Value .fp32 :=
  CandidatePosition.firstAngle shifted ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩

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
      MemoryAs t "candidate_vcat_5" 64 (fun i => fp (firstRow shifted i)) ∧
      OriginLanes t "candidate_vmul_18" (CandidatePosition.firstAngle shifted) := by
  let m := TrigonometricProfile.primitive rest
  let restWithTrig := TrigonometricProfile.withSincos rest
  obtain ⟨a, freqRun, coeff⟩ := FrequencyRun.Candidate.execute restWithTrig shifted s
  let b := (CandidatePosition.evaluate m 2048 shifted a).val
  have angleRun : Trace (TrigonometricProfile.backend rest) limits (CandidatePosition.code 2048 shifted).surfaceBody a b :=
    ⟨(CandidatePosition.evaluate m 2048 shifted a).property,
      CandidatePosition.safe m 2048 shifted a limits (by decide +kernel) (by decide +kernel)⟩
  have angles := CandidatePosition.first_angles restWithTrig 2048 shifted a (by decide) coeff
  let t := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_5" b).val
  have gatherRaw : Trace (TrigonometricProfile.backend rest) limits
      (CandidateAngleGather.code 8192 "candidate_vcat_5").surfaceBody b t :=
    ⟨(CandidateAngleGather.evaluate m 8192 "candidate_vcat_5" b).property,
      CandidateAngleGather.safe m 8192 "candidate_vcat_5" b limits (by decide +kernel) (by decide +kernel)⟩
  have gather := pin gatherRaw (CandidateAngleGather.query_source shifted)
  have sequence := freqRun.concat ((pin angleRun (CandidatePosition.source shifted)).concat gather)
  refine ⟨t, pin sequence (partition shifted), ?_, ?_⟩
  · exact CandidateAngleGather.first_row m 8192 "candidate_vcat_5" b (by decide) _ angles
  · intro i
    exact (preserved (TrigonometricProfile.backend rest) "candidate_vmul_18" i.val _
      (query_avoids_angles shifted) b t gather.ran).trans (angles i)

attribute [local irreducible] CandidateAngleGather.evaluate SourceLayout.candidateBody in
theorem key (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" (CandidatePosition.firstAngle shifted)) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 261 |>.take 5) s t ∧
      MemoryAs t "candidate_vcat_6" 64 (fun i => fp (firstRow shifted i)) := by
  let m := TrigonometricProfile.primitive rest
  let names := CandidateAngleGather.keyNames
  let a := relabel names.symm s
  let t := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_6" a).val
  have src := (CandidateAngleGather.evaluate m 8192 "candidate_vcat_6" a).property
  have safe := CandidateAngleGather.safe m 8192 "candidate_vcat_6" a limits
    (by decide +kernel) (by decide +kernel)
  obtain ⟨ran, checked⟩ := (CandidateAngleGather.key_source shifted).transfer
    (TrigonometricProfile.backend rest) limits s t src safe
  have input (i : Fin 32) :=
    (relabel_mem names.symm s "candidate_vmul_18" i.val).trans (angles i)
  have data := CandidateAngleGather.first_row m 8192 "candidate_vcat_6" a (by decide)
    (CandidatePosition.firstAngle shifted) input
  refine ⟨relabel names t, ⟨ran, checked⟩, ?_⟩
  intro i inside
  exact (relabel_mem names t "candidate_vcat_6" i).trans (data i inside)

#axiomsClean query_avoids_angles
#axiomsClean partition
#axiomsClean query
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAnglesRun
