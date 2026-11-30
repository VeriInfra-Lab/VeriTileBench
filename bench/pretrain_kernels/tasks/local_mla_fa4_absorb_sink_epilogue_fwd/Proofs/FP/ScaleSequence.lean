import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ValueReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ScaleSequence

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback (ZeroProducts)
open ScaleValues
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
    (source.drop 505).take 5 ++ (source.drop 510).take 5 = (source.drop 505).take 10 := rfl

attribute [local irreducible] WidenValues.evaluate MultiplyScale.evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (values : ZeroProducts s "candidate_vcat_2" 1048576)
    (scale : Packed s "candidate_vwhere" zero32) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 505).take 10) s t ∧
      MemoryAs t "candidate_vmul_22" 4096 (fun _ => fp zero32) := by
  let m := primitive rest
  let a := (WidenValues.evaluate m 1048576 s).val
  let t := (MultiplyScale.evaluate m 1048576 a).val
  have ra := EpilogueFrame.bind (WidenValues.trace m 1048576 s bounds
    (by decide) (by decide +kernel) (by decide +kernel)) WidenValues.source
  have rt := EpilogueFrame.bind (MultiplyScale.trace m 1048576 a bounds
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) MultiplyScale.source
  have za := ValueReadback.widen_vanishes rest 1048576 s (by decide) values
  have zt := ValueReadback.zeroed_values rest 1048576 a (by decide) za
    (EpilogueFrame.packed ra (by decide +kernel) scale)
  exact ⟨t, EpilogueFrame.bind (ra.concat rt) partition, zt⟩

attribute [local irreducible] NarrowValues.evaluate Kernels.candidate in
theorem narrow (rest : Algebra Word) (s : State Word) (zero : MemoryAs s "candidate_vmul_22" 4096 (fun _ => fp zero32)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 515).take 5) s t ∧
     MemoryAs t "candidate_vto_copy_34" 4096 (fun _ => bf plus16) := by
  let m := primitive rest
  let t := (NarrowValues.evaluate m 1048576 s).val
  have ran := EpilogueFrame.bind (NarrowValues.trace m 1048576 s bounds
    (by decide) (by decide +kernel) (by decide +kernel)) NarrowValues.source
  exact ⟨t, ran, ValueReadback.narrow_zero rest 1048576 s (by decide) zero⟩

#axiomsClean execute
#axiomsClean narrow

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ScaleSequence
