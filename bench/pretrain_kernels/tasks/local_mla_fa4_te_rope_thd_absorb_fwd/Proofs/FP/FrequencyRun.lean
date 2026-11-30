import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceExponentSeed
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.FrequencyRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev limits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem bind {M : Algebra Word} {s t : State Word} {code target : List ComputeStmt}
    (ran : Trace M limits code s t) (exactCode : code = target) : Trace M limits target s t :=
  Eq.mp (congrArg (fun body => Trace M limits body s t) exactCode) ran

namespace Reference

open OriginalAngleCode

private abbrev original :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.original.surfaceBody

/-- The input position writes occupy two extra register groups before the unchanged
frequency computation. The storage names and addresses are shared. -/
private def names : Renaming :=
  ⟨(List.formPerm (["r16_z", "r18_z", "r20_z", "r22_z"] : List RegName))
    |>.trans (List.formPerm (["r17_z", "r19_z", "r21_z"] : List RegName))
    |>.trans (List.formPerm (["r16_value", "r18_value", "r20_value", "r22_value"] : List RegName))
    |>.trans (List.formPerm (["r17_value", "r19_value", "r21_value"] : List RegName)),
    Equiv.refl _⟩

private theorem tail_source : ProgramCorrespondence names ((original.drop 85).take 20)
    ((SourceLayout.referenceBody Bool.false).drop 93 |>.take 20) := by
  prove_register_correspondence

private theorem same_source (shifted : Bool) :
    ((SourceLayout.referenceBody shifted).drop 93).take 20 =
      ((SourceLayout.referenceBody Bool.false).drop 93).take 20 := by
  cases shifted <;> rfl

private theorem donor_source :
    (Exponent.code 32).surfaceBody ++ ((Power.code 32).surfaceBody ++
      ((Reciprocal.code 32).surfaceBody ++ (Frequency.code 32).surfaceBody)) =
        (original.drop 85).take 20 := rfl

private theorem whole_source (shifted : Bool) :
    ((SourceLayout.referenceBody shifted).drop 88).take 5 ++
      ((SourceLayout.referenceBody shifted).drop 93).take 20 =
        ((SourceLayout.referenceBody shifted).drop 88).take 25 := by
  cases shifted <;> rfl

attribute [local irreducible] ReferenceExponentSeed.evaluate Exponent.evaluate Power.evaluate
  Reciprocal.evaluate Frequency.evaluate SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model (primitive rest)) limits ((SourceLayout.referenceBody shifted).drop 88 |>.take 25) s t ∧
      OriginLanes t "vmul_7" CandidatePosition.frequency := by
  let m := primitive rest
  let u := (ReferenceExponentSeed.evaluate m 32 s).val
  let a := relabel names.symm u
  let b := (Exponent.evaluate m 32 a).val
  let c := (Power.evaluate m 32 b).val
  let d := (Reciprocal.evaluate m 32 c).val
  let t := (Frequency.evaluate m 32 d).val
  have seed := bind (ReferenceExponentSeed.trace m 32 s limits (by decide) (by decide +kernel))
    (ReferenceExponentSeed.source shifted)
  have rb := Exponent.trace m 32 a limits (by decide) (by decide +kernel) (by decide +kernel)
  have rc := Power.trace m 32 b limits (by decide) (by decide +kernel) (by decide +kernel)
  have rd := Reciprocal.trace m 32 c limits (by decide) (by decide +kernel) (by decide +kernel)
  have rt := Frequency.trace m 32 d limits (by decide) (by decide +kernel) (by decide +kernel)
  have checked := bind (rb.concat (rc.concat (rd.concat rt))) donor_source
  obtain ⟨ran, safe⟩ := tail_source.transfer (model m) limits u t checked.ran checked.safe
  have wa := ReferenceExponentSeed.twice_lane rest 32 s (Nat.le_refl _)
  have wb := OriginalAngles.exponents rest 32 a (Nat.le_refl _) (fun i =>
    (relabel_mem names.symm u "vto_copy_14" i.val).trans (wa i))
  have wc := OriginalAngles.powers rest 32 b (Nat.le_refl _) wb
  have wd := OriginalAngles.reciprocals rest 32 c (Nat.le_refl _) wc
  have words := OriginalAngles.frequencies rest 32 d (Nat.le_refl _) wd
  have tail := bind ⟨ran, safe⟩ (same_source shifted).symm
  refine ⟨relabel names t, bind (seed.concat tail) (whole_source shifted), ?_⟩
  intro lane
  have cell := relabel_mem names t "vmul_7" lane.val
  change (relabel names t).mem "vmul_7" lane.val = t.mem "vmul_7" lane.val at cell
  exact cell.trans (words lane)

#axiomsClean tail_source
#axiomsClean same_source
#axiomsClean donor_source
#axiomsClean whole_source
#axiomsClean execute

end Reference

namespace Candidate

open CandidateAngleCode

private theorem exact_source (shifted : Bool) :
    (Exponent.code 32).surfaceBody ++ ((Power.code 32).surfaceBody ++
      ((Reciprocal.code 32).surfaceBody ++ (Frequency.code 32).surfaceBody)) =
      ((SourceLayout.candidateBody shifted).drop 186).take 20 := by
  cases shifted <;> rfl

attribute [local irreducible] Exponent.evaluate Power.evaluate Reciprocal.evaluate
  Frequency.evaluate SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (model (primitive rest)) limits ((SourceLayout.candidateBody shifted).drop 186 |>.take 20) s t ∧
      OriginLanes t "candidate_vmul_17" CandidatePosition.frequency := by
  let m := primitive rest
  let a := (Exponent.evaluate m 32 s).val
  let b := (Power.evaluate m 32 a).val
  let c := (Reciprocal.evaluate m 32 b).val
  let t := (Frequency.evaluate m 32 c).val
  have ra := Exponent.trace m 32 s limits (by decide) (by decide +kernel)
  have rb := Power.trace m 32 a limits (by decide) (by decide +kernel) (by decide +kernel)
  have rc := Reciprocal.trace m 32 b limits (by decide) (by decide +kernel) (by decide +kernel)
  have rt := Frequency.trace m 32 c limits (by decide) (by decide +kernel) (by decide +kernel)
  have wa := CandidateAngles.exponents rest 32 s (Nat.le_refl _)
  have wb := CandidateAngles.powers rest 32 a (Nat.le_refl _) wa
  have wc := CandidateAngles.reciprocals rest 32 b (Nat.le_refl _) wb
  exact ⟨t, bind (ra.concat (rb.concat (rc.concat rt))) (exact_source shifted),
    CandidateAngles.frequencies rest 32 c (Nat.le_refl _) wc⟩

#axiomsClean exact_source
#axiomsClean execute

end Candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.FrequencyRun
