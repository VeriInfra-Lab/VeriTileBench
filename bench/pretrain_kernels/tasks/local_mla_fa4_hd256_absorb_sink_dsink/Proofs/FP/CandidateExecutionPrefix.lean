import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateKeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateExecutionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf headLane model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferenceExecution (arithmetic)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 19000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev block (offset count : Nat) := (body.drop offset).take count
private abbrev primitive (rest : Algebra Word) := projectionRest (witnessRest (literalRest (withBf16Sums (withKeyWidth rest))))

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  sink : CandidateAttentionInput.SavedSink s
  gradient : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vbmm_4" 393216 (fun i => CandidateKeyProjection.outputWord (i % 1536))
  value : MemoryAs s "candidate_vbmm_5" 524288 (fun i => CandidateValueProjection.outputWord (i % 2048))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem projection_layout : block 266 8 ++ (block 274 4 ++ block 278 4) = block 266 16 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (arithmetic rest) limits (body.take 282) s t ∧ Ready t := by
  obtain ⟨a, initial, prepared⟩ := CandidateAttentionInput.execute rest s input sink gradient
  obtain ⟨b, projection, projected⟩ :=
    CandidateGradientProjection.execute (primitive rest) a prepared.gradient prepared.outputWeight
  obtain ⟨c, keyRun, key⟩ := CandidateKeyProjection.execute (primitive rest) b
    (keep projection (by decide +kernel) prepared.key) (keep projection (by decide +kernel) prepared.keyHeads)
  have throughKey := projection.concat keyRun
  obtain ⟨t, valueRun, value⟩ := CandidateValueProjection.execute (primitive rest) c
    (keep throughKey (by decide +kernel) prepared.key) (keep throughKey (by decide +kernel) prepared.keyHeads)
  have remaining := keyRun.concat valueRun
  have complete : Trace (arithmetic rest) limits (block 266 16) a t :=
    projection_layout ▸ projection.concat remaining
  exact ⟨t, concatenate_prefix (body := body) initial complete,
    ⟨keep complete (by decide +kernel) prepared.query, keep complete (by decide +kernel) prepared.queryRotary,
      keep complete (by decide +kernel) prepared.keyRotary, keep complete (by decide +kernel) prepared.sink,
      keep remaining (by decide +kernel) projected, keep valueRun (by decide +kernel) key, value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateExecutionPrefix
