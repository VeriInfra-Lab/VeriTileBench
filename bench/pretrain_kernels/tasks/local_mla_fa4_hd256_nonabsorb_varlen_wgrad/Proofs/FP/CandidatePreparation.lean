import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.GeometryAll
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateCastTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePreparation
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp inverse16 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 23000000
private abbrev limits := ProjectionPrefix.bounds
private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
private abbrev part (start len : Nat) := (body.drop start).take len
private abbrev rawKey (s : State Word) := MemoryAs s "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16))
private abbrev rawOutput (s : State Word) := MemoryAs s "candidate_vmul_6" 1048576 (fun _ => fp FP.PermuteProbabilityPair.zero32)

private theorem raw (rest : Algebra Word) (s a : State Word) (input : ProjectionPrefix.Input s)
    (prefixRun : Trace (machine rest) limits (body.take 70) s a) : rawKey a ∧ rawOutput a := by
  let cfg := literalRest (GeometryBackend.startInput rest)
  have ports : candidateProjectionPorts.all (fun port => decide (port.2 ≤ limits port.1)) = Bool.true := by decide +kernel
  have fits (r : RegionName) (n : Nat) (mem : (r,n) ∈ candidateProjectionPorts) : n ≤ limits r :=
    of_decide_eq_true (List.all_eq_true.mp ports (r,n) mem)
  obtain ⟨c, run, _, _, _, _, k, o, _, _⟩ := candidate_projection_prefix cfg limits fits s input.tokens
    input.queryProjection input.queryBias input.queryHeads input.keyProjection input.keyBias input.keyHeads input.outputWeights
  have exactRun : Trace (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model (GeometryBackend.startInput rest))
      limits (body.take 50) s c := pin run (by rfl)
  rw [GeometryBackend.agree rest] at exactRun
  have cut : body.take 50 ++ part 50 20 = body.take 70 := rfl
  obtain ⟨u, earlier, restRun⟩ := split (pin prefixRun cut.symm)
  have same := Option.some.inj (exactRun.ran.symm.trans earlier.ran)
  subst u
  exact ⟨keep restRun (by decide +kernel) k, keep restRun (by decide +kernel) o⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (machine rest) limits (part 0 70 ++ (part 75 5 ++ (part 80 64 ++ part 70 5))) s t ∧
      ProjectionPrefix.Prepared "candidate_" t ∧ FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  let cfg := witnessRest (literalRest (GeometryBackend.startInput rest))
  obtain ⟨old, base, prepared⟩ := ProjectionPrefix.candidate_prepares (GeometryBackend.startInput rest) s input
  rw [GeometryBackend.agree rest] at base
  have cut : body.take 70 ++ part 70 10 = body.take 80 := rfl
  obtain ⟨a, initial, tail⟩ := split (pin base cut.symm)
  obtain ⟨keyWords, outputWords⟩ := raw rest s a input initial
  have before {r : RegionName} {n : Nat} {f : Nat → Cell Word} (free : (part 70 10).all (avoids r) = Bool.true)
      (readback : MemoryAs old r n f) : MemoryAs a r n f :=
    fun i hi => (preserved _ r i _ free a old tail.ran).symm.trans (readback i hi)
  let b := (runCandidate15 cfg 1048576 a).val
  have outputRun : Trace (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model (GeometryBackend.startInput rest))
      limits (part 75 5) a b := pin (trace_candidate_cast_15 cfg limits a (by decide +kernel) (by decide +kernel)) (by rfl)
  rw [GeometryBackend.agree rest] at outputRun
  have output := stageWordsCandidate15 cfg 1048576 a (by decide) outputWords
  obtain ⟨e, trig, cos, sin⟩ := local_mla_fa4_hd256_nonabsorb_varlen_dx.GeometryAll.execute (GeometryBackend.geometricInput rest) b
  have through := outputRun.concat trig
  let t := (runCandidate14 cfg 917504 e).val
  have keyRun : Trace (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model (GeometryBackend.startInput rest))
      limits (part 70 5) e t := pin (trace_candidate_cast_14 cfg limits e (by decide +kernel) (by decide +kernel)) (by rfl)
  rw [GeometryBackend.agree rest] at keyRun
  have keys := stageWordsCandidate14 cfg 917504 e (by decide) (keep through (by decide +kernel) keyWords)
  have extra := outputRun.concat (trig.concat keyRun)
  exact ⟨t, pin (initial.concat extra) (by rfl),
    ⟨keep extra (by decide +kernel) (before (by decide +kernel) prepared.tokens),
     keep extra (by decide +kernel) (before (by decide +kernel) prepared.queryWeights),
     keep extra (by decide +kernel) (before (by decide +kernel) prepared.queryNorm),
     keep extra (by decide +kernel) (before (by decide +kernel) prepared.queryHeads),
     keep extra (by decide +kernel) (before (by decide +kernel) prepared.keyWeights),
     keep extra (by decide +kernel) (before (by decide +kernel) prepared.keyNorm),
     keys, keep (trig.concat keyRun) (by decide +kernel) output⟩,
     finite_keep keyRun (by decide +kernel) cos, finite_keep keyRun (by decide +kernel) sin⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePreparation
