import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateQueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateKeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateAttentionInput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferenceExecution (arithmetic trace_key)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 19000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev block (offset count : Nat) := (body.drop offset).take count
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)
private abbrev keyCfg (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

abbrev SavedSink (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf (FP.Value.infinity .bf16 Bool.true))

private abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

private abbrev Weights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))

private abbrev OutputWeights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)

private abbrev Gradient (s : State Word) := MemoryAs s "input1" 131072 (fun _ => bf plus16)

structure Ready (s : State Word) : Prop where
  query : Query s
  key : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  keyHeads : Weights s
  outputWeight : OutputWeights s
  sink : SavedSink s
  gradient : Gradient s

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem normalized_layout :
    block 90 57 ++ block 147 49 = block 90 106 := rfl

private theorem rotated_layout :
    block 196 35 ++ block 231 35 = block 196 70 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem through_normalization (rest : Algebra Word) (s : State Word)
    (input : ReferencePrefix.Inputs s) (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits (body.take 196) s t ∧ Query t ∧
      MemoryAs t "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512)))) ∧
      MemoryAs t "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent) ∧
      Weights t ∧ OutputWeights t ∧ SavedSink t := by
  obtain ⟨a, initial, p, saved⟩ := CandidateInitial.execute (cfg rest) s input sink
  obtain ⟨b, queryTrace, query⟩ :=
    CandidateQuery.execute (cfg rest) a p.tokens p.queryWeight p.queryGain p.queryHeads
  have weights : MemoryAs a "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i live
    simpa only [initialLatent, decide_eq_true_eq] using p.keyWeight i live
  obtain ⟨t, keyRun, latent, key⟩ := CandidateKey.execute (keyCfg rest) b
    (keep queryTrace (by decide +kernel) p.tokens)
    (keep queryTrace (by decide +kernel) weights)
    (keep queryTrace (by decide +kernel) p.keyGain)
  have keyTrace := trace_key rest keyRun
  have normalized : Trace (arithmetic rest) limits (block 90 106) a t :=
    normalized_layout ▸ queryTrace.concat keyTrace
  exact ⟨t, concatenate_prefix (body := body) initial normalized,
    keep keyTrace (by decide +kernel) query, latent, key,
    keep normalized (by decide +kernel) p.keyHeads,
    keep normalized (by decide +kernel) p.outputWeight, keep normalized (by decide +kernel) saved⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) (gradient : Gradient s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 266) s t ∧ Ready t := by
  obtain ⟨a, normalized, query, latent, key, heads, weight, saved⟩ :=
    through_normalization rest s input sink
  obtain ⟨b, queryRun, queryRope⟩ := CandidateQueryRotary.execute (cfg rest) a query
  obtain ⟨t, keyRun, keyRope⟩ := CandidateKeyRotary.execute (keyCfg rest) b
    (keep queryRun (by decide +kernel) latent)
  have keyTrace := trace_key rest keyRun
  have rotated : Trace (arithmetic rest) limits (block 196 70) a t :=
    rotated_layout ▸ queryRun.concat keyTrace
  have complete := concatenate_prefix (body := body) normalized rotated
  exact ⟨t, complete, ⟨keep rotated (by decide +kernel) query, keep rotated (by decide +kernel) key,
    keep keyTrace (by decide +kernel) queryRope, keyRope, keep rotated (by decide +kernel) heads,
    keep rotated (by decide +kernel) weight, keep rotated (by decide +kernel) saved,
    keep complete (by decide +kernel) gradient⟩⟩

#axiomsClean through_normalization
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateAttentionInput
