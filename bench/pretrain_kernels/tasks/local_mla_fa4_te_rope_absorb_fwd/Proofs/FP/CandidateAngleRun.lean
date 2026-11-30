import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngleRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateAngleCode
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev candidateSource := Kernels.candidate.surfaceBody
private abbrev profile (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem partition :
    (candidateSource.drop 186).take 5 ++ ((candidateSource.drop 191).take 5 ++
      ((candidateSource.drop 196).take 5 ++ ((candidateSource.drop 201).take 5 ++
        (candidateSource.drop 206).take 5))) = (candidateSource.drop 186).take 25 := rfl

private theorem bind {M : Algebra Word} {s t : State Word} {source target : List ComputeStmt}
    (ran : Trace M bounds source s t) (exactSource : source = target) :
    Trace M bounds target s t := exactSource ▸ ran

attribute [local irreducible] Exponent.evaluate Power.evaluate Reciprocal.evaluate Frequency.evaluate Angle.evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (ProjectionRun.backend rest) bounds ((candidateSource.drop 186).take 25) s t ∧
      CandidateAngles.OriginLanes t "candidate_vmul_18" (fun _ => zero32) := by
  let m := profile rest
  let a := (Exponent.evaluate m 32 s).val
  let b := (Power.evaluate m 32 a).val
  let c := (Reciprocal.evaluate m 32 b).val
  let d := (Frequency.evaluate m 32 c).val
  let t := (Angle.evaluate m 4096 d).val
  have ra := bind (Exponent.trace m 32 s bounds (by decide) (by decide +kernel)) Exponent.source
  have rb := bind (Power.trace m 32 a bounds (by decide) (by decide +kernel) (by decide +kernel)) Power.source
  have rc := bind (Reciprocal.trace m 32 b bounds (by decide) (by decide +kernel) (by decide +kernel))
    Reciprocal.source
  have rd := bind (Frequency.trace m 32 c bounds (by decide) (by decide +kernel) (by decide +kernel))
    Frequency.source
  have rt := bind (Angle.trace m 4096 d bounds (by decide) (by decide +kernel) (by decide +kernel)) Angle.source
  have ea := CandidateAngles.exponents rest 32 s (Nat.le_refl _)
  have pb := CandidateAngles.powers rest 32 a (Nat.le_refl _) ea
  have rcWords := CandidateAngles.reciprocals rest 32 b (Nat.le_refl _) pb
  have fd := CandidateAngles.frequencies rest 32 c (Nat.le_refl _) rcWords
  exact ⟨t, bind (ra.concat (rb.concat (rc.concat (rd.concat rt)))) partition,
    CandidateAngles.first_angles rest 4096 d (by decide) fd⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngleRun
