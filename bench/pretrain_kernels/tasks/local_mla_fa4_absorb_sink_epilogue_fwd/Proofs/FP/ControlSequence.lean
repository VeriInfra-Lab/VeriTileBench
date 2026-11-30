import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ControlReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.LogitSequence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlSequence

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ControlScale
open ControlReadback (Flags)
open LogitReadback (Packed)
open WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody

private theorem partition :
    (source.drop 488).take 4 ++ ((source.drop 492).take 4 ++
      ((source.drop 496).take 4 ++ (source.drop 500).take 5)) = (source.drop 488).take 17 := rfl

private theorem flags {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} (ran : Trace M bounds code a b)
    (absent : code.all
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r) = Bool.true)
    (known : Flags a r Bool.false) : Flags b r Bool.false :=
  fun g => (EpilogueFrame.memory ran r absent g.val).trans (known g)

attribute [local irreducible] LogitsIsNegInf.evaluate ScaleIsNegInf.evaluate BothNegInf.evaluate
  PickScale.evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : LogitSequence.Readings s) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 488).take 17) s t ∧
      Packed t "candidate_vwhere" zero32 := by
  let m := primitive rest
  let a := (LogitsIsNegInf.evaluate m 2048 s).val
  let b := (ScaleIsNegInf.evaluate m 2048 a).val
  let c := (BothNegInf.evaluate m 2048 b).val
  let t := (PickScale.evaluate m 2048 c).val
  have ra := EpilogueFrame.bind (LogitsIsNegInf.trace m 2048 s bounds
    (by decide) (by decide +kernel) (by decide +kernel)) LogitsIsNegInf.source
  have rb := EpilogueFrame.bind (ScaleIsNegInf.trace m 2048 a bounds
    (by decide) (by decide +kernel) (by decide +kernel)) ScaleIsNegInf.source
  have rc := EpilogueFrame.bind (BothNegInf.trace m 2048 b bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) BothNegInf.source
  have rd := EpilogueFrame.bind (PickScale.trace m 2048 c bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) PickScale.source
  have ha := ControlReadback.logit_is_finite rest 2048 s (by decide) data.logit
  have hb := ControlReadback.scale_not_neg_inf rest 2048 a (by decide)
    (EpilogueFrame.packed ra (by decide +kernel) data.sum)
  have hc := ControlReadback.both_false rest 2048 b (by decide) (flags rb (by decide +kernel) ha) hb
  have ht := ControlReadback.pick_zero rest 2048 c (by decide) hc
    (EpilogueFrame.packed (ra.concat (rb.concat rc)) (by decide +kernel) data.factor)
  exact ⟨t, EpilogueFrame.bind (ra.concat (rb.concat (rc.concat rd))) partition, ht⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlSequence
