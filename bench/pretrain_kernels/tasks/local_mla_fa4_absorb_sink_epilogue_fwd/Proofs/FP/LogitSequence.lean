import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogitSequence

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open CombineLogits
open LogitReadback (Reduced Packed)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody
private abbrev score := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

structure Readings (s : State Word) : Prop where
  logit : Packed s "candidate_vcat_3" score
  sum : Packed s "candidate_vlogaddexp" positiveInfinity
  factor : Packed s "candidate_vexp" zero32

private theorem partition :
    (source.drop 463).take 5 ++ ((source.drop 468).take 5 ++ ((source.drop 473).take 5 ++
      ((source.drop 478).take 5 ++ (source.drop 483).take 5))) = (source.drop 463).take 25 := rfl

attribute [local irreducible] ConcatLogits.evaluate WidenSink.evaluate LogAddExp.evaluate
  SubtractScale.evaluate Exponential.evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (lse : Reduced s "candidate_vlogsumexp")
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 463).take 25) s t ∧ Readings t := by
  let m := primitive rest
  let a := (ConcatLogits.evaluate m 2048 s).val
  let b := (WidenSink.evaluate m 8 a).val
  let c := (LogAddExp.evaluate m 2048 b).val
  let d := (SubtractScale.evaluate m 2048 c).val
  let t := (Exponential.evaluate m 2048 d).val
  have ra := EpilogueFrame.bind (ConcatLogits.trace m 2048 s bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) ConcatLogits.source
  have rb := EpilogueFrame.bind (WidenSink.trace m 8 a bounds
    (by decide) (by decide +kernel) (by decide +kernel)) WidenSink.source
  have rc := EpilogueFrame.bind (LogAddExp.trace m 2048 b bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) LogAddExp.source
  have rd := EpilogueFrame.bind (SubtractScale.trace m 2048 c bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) SubtractScale.source
  have re := EpilogueFrame.bind (Exponential.trace m 2048 d bounds
    (by decide) (by decide +kernel) (by decide +kernel)) Exponential.source
  have qa : Packed a "candidate_vcat_3" score := LogitReadback.concat_logits rest 2048 s (by decide) lse
  have sb : Packed b "candidate_vto_copy_32" _ := LogitReadback.widen_sink rest 8 a (by decide)
    (EpilogueFrame.region ra (by decide +kernel) sink)
  have qb := EpilogueFrame.packed rb (by decide +kernel) qa
  have qc := EpilogueFrame.packed rc (by decide +kernel) qb
  have sc : Packed c "candidate_vlogaddexp" positiveInfinity := LogitReadback.log_add_exp rest 2048 b (by decide) qb sb
  have xd := LogitReadback.subtract_scale rest 2048 c (by decide) qc sc
  have xt := LogitReadback.exponential rest 2048 d (by decide) xd
  refine ⟨t, EpilogueFrame.bind (ra.concat (rb.concat (rc.concat (rd.concat re)))) partition, ?_⟩
  exact ⟨EpilogueFrame.packed (rd.concat re) (by decide +kernel) qc,
    EpilogueFrame.packed (rd.concat re) (by decide +kernel) sc, xt⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogitSequence
