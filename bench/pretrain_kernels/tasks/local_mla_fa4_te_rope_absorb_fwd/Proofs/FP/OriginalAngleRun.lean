import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleOuter

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalAngleRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open OriginalAngleCode
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev source := Kernels.original.surfaceBody
private abbrev profile (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem partition :
    (source.drop 80).take 5 ++ ((source.drop 85).take 5 ++ ((source.drop 90).take 5 ++
      ((source.drop 95).take 5 ++ ((source.drop 100).take 5 ++ ((source.drop 105).take 5 ++
        (source.drop 110).take 4))))) = (source.drop 80).take 34 := rfl

private theorem bind {M : Algebra Word} {s t : State Word} {source target : List ComputeStmt}
    (ran : Trace M bounds source s t) (exactSource : source = target) :
    Trace M bounds target s t := exactSource ▸ ran

attribute [local irreducible] TwiceLane.evaluate Exponent.evaluate Power.evaluate
  Reciprocal.evaluate Frequency.evaluate TokenIndex.evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (ProjectionRun.backend rest) bounds ((source.drop 80).take 34) s t ∧
      (∀ i < 32, t.mem "vbmm" (i * 128) = fp zero32) := by
  let m := profile rest
  let a := (TwiceLane.evaluate m 32 s).val
  let b := (Exponent.evaluate m 32 a).val
  let c := (Power.evaluate m 32 b).val
  let d := (Reciprocal.evaluate m 32 c).val
  let e := (Frequency.evaluate m 32 d).val
  let f := (TokenIndex.evaluate m 128 e).val
  have ra := bind (TwiceLane.trace m 32 s bounds (by decide) (by decide +kernel)) TwiceLane.source
  have rb := bind (Exponent.trace m 32 a bounds (by decide) (by decide +kernel) (by decide +kernel))
    Exponent.source
  have rc := bind (Power.trace m 32 b bounds (by decide) (by decide +kernel) (by decide +kernel)) Power.source
  have rd := bind (Reciprocal.trace m 32 c bounds (by decide) (by decide +kernel) (by decide +kernel))
    Reciprocal.source
  have re := bind (Frequency.trace m 32 d bounds (by decide) (by decide +kernel) (by decide +kernel))
    Frequency.source
  have rf := bind (TokenIndex.trace m 128 e bounds (by decide) (by decide +kernel)) TokenIndex.source
  have ea := OriginalAngles.twice_lane rest 32 s (Nat.le_refl _)
  have ex := OriginalAngles.exponents rest 32 a (Nat.le_refl _) ea
  have power := OriginalAngles.powers rest 32 b (Nat.le_refl _) ex
  have reciprocal := OriginalAngles.reciprocals rest 32 c (Nat.le_refl _) power
  have frequencies := OriginalAngles.frequencies rest 32 d (Nat.le_refl _) reciprocal
  have token := OriginalAngles.first_token rest 128 e (by decide)
  obtain ⟨t, rt, seen⟩ := AngleOuter.execute rest bounds f (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun i => (TokenIndex.frame m 128 e "vmul_7" i.val (Or.inl (by decide))).trans (frequencies i))
    token
  exact ⟨t, bind (ra.concat (rb.concat (rc.concat (rd.concat (re.concat (rf.concat rt)))))) partition, seen⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalAngleRun
