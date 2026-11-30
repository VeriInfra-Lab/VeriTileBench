import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.InitialProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateExecutionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open NormalizationWords (withKeyWidth)
open ProjectionPrelude (Inputs Prepared)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open WitnessFrames (concatenate_prefix)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

private abbrev surface := SourceLayout.candidate
private abbrev limits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds

structure Ready (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vbmm_4" 262144 (fun i => CandidateKeyValue.Key.outputWord (i % 1024))
  value : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
  gradient : MemoryAs s "candidate_vmm_8" 262144 (fun _ => bf plus16)

structure Seed (s : State Word) : Prop where
  attention : CandidateAttentionInput.Ready s
  sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)
  gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (before : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i code frame s t ran.ran).trans (before i live)

private theorem keep_prepared {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits ((surface.drop 80).take 10) s t)
    (p : Prepared "candidate_" s) : Prepared "candidate_" t :=
  ⟨keep ran (by decide +kernel) p.tokens,
    keep ran (by decide +kernel) p.queryWeight,
    keep ran (by decide +kernel) p.queryGain,
    keep ran (by decide +kernel) p.queryHeads,
    keep ran (by decide +kernel) p.keyWeight,
    keep ran (by decide +kernel) p.keyGain,
    keep ran (by decide +kernel) p.keyHeads,
    keep ran (by decide +kernel) p.outputWeight⟩

private abbrev projectionCode := (surface.drop 266).take 8
private abbrev keyCode := (surface.drop 274).take 4
private abbrev valueCode := (surface.drop 278).take 4

private theorem latent_preserved :
    (projectionCode ++ keyCode).all (avoids "candidate_vto_copy_22") = Bool.true :=
  by decide +kernel

private theorem heads_preserved :
    (projectionCode ++ keyCode).all (avoids "candidate_vto_copy_5") = Bool.true :=
  by decide +kernel

private def outputPorts : List RegionName :=
  ["candidate_vto_copy_18", "candidate_vmm_1", "candidate_vcat", "candidate_vcat_1"]

private theorem output_preserved (r : RegionName) (known : r ∈ outputPorts) :
    ((projectionCode ++ keyCode) ++ valueCode).all (avoids r) = Bool.true := by
  have certified :
      outputPorts.all (fun p => ((projectionCode ++ keyCode) ++ valueCode).all (avoids p)) =
        Bool.true := by decide +kernel
  exact List.all_eq_true.mp certified r known

private theorem key_preserved : valueCode.all (avoids "candidate_vbmm_4") = Bool.true :=
  by decide +kernel

private theorem gradient_preserved :
    (keyCode ++ valueCode).all (avoids "candidate_vmm_8") = Bool.true :=
  by decide +kernel

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
theorem prepare (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.backend rest) limits (surface.take 266) s t ∧ Seed t := by
  let extended := withKeyWidth (Model.before_key_width (withBf16Sums rest))
  obtain ⟨a, initial, packed, raw⟩ := InitialProjection.candidate extended s input sink
  obtain ⟨b, setup, scaled⟩ := SinkPreparation.execute_candidate rest a raw
  obtain ⟨c, preparation, data⟩ := CandidateAttentionInput.execute (withBf16Sums rest) b
    (keep_prepared setup packed)
  have before := concatenate_prefix (body := surface)
    (concatenate_prefix (body := surface) initial setup) preparation
  exact ⟨c, before, ⟨data, keep preparation (by decide +kernel) scaled, keep before (by decide +kernel) gradient⟩⟩

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.backend rest) limits (surface.take 282) s t ∧ Ready t := by
  let primitive := Model.primitive (withBf16Sums rest)
  obtain ⟨c, before, ready⟩ := prepare rest s input sink gradient
  let data := ready.attention
  obtain ⟨d, gradientRun, projected⟩ := CandidateGradientProjection.execute primitive c
    ready.gradient data.outputWeight
  obtain ⟨e, keyRun, key⟩ := CandidateKeyValue.Key.execute primitive d
    (keep gradientRun (by decide +kernel) data.keyLatent)
    (keep gradientRun (by decide +kernel) data.keyHeads)
  have throughKey := gradientRun.concat keyRun
  obtain ⟨t, valueRun, value⟩ := CandidateKeyValue.Value.execute primitive e
    (keep throughKey latent_preserved data.keyLatent)
    (keep throughKey heads_preserved data.keyHeads)
  have finish := throughKey.concat valueRun
  have complete := concatenate_prefix (body := surface)
    (concatenate_prefix (body := surface) (concatenate_prefix (body := surface) before gradientRun) keyRun)
    valueRun
  exact ⟨t, complete,
    ⟨keep finish (output_preserved _ (by decide +kernel)) ready.sink,
      keep finish (output_preserved _ (by decide +kernel)) data.query,
      keep finish (output_preserved _ (by decide +kernel)) data.queryRotation,
      keep finish (output_preserved _ (by decide +kernel)) data.keyRotation,
      keep valueRun key_preserved key,
      value,
      keep (keyRun.concat valueRun) gradient_preserved projected⟩⟩

#axiomsClean keep
#axiomsClean keep_prepared
#axiomsClean prepare
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateExecutionPrefix
