import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 16000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev body := Kernels.candidate.surfaceBody

private theorem keep {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs a r n word) :
    MemoryAs b r n word :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)

attribute [local irreducible] CandidateOutputJoin.evaluate CandidateOutputStore.evaluate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) limits body s t ∧
      t.mem "out" 0 = bf plus16 := by
  let G := GeometryBackend.geometricInput rest
  let M := primitive G
  obtain ⟨a, scores, firstScore, values, outputWeights⟩ := CandidateAttentionInput.execute rest s input
  obtain ⟨b, probability, weights⟩ := CandidateProbabilities.execute (profile (withSincos G)) a firstScore
  obtain ⟨c, projectedValues, firstRows⟩ := FirstValues.execute M b weights
    (keep probability (by decide +kernel) values)
  obtain ⟨d, later, stillZero⟩ := CandidateLaterSegments.execute M c firstRows
  let joined := (CandidateOutputJoin.evaluate M 262144 d).val
  have join : Trace (model M) limits ((body.drop 506).take 5) d joined := pin
    ⟨(CandidateOutputJoin.evaluate M 262144 d).property,
      CandidateOutputJoin.safe M 262144 d limits (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide +kernel)⟩ CandidateOutputJoin.source
  have rows := CandidateOutputJoin.words M 262144 d (by decide) stillZero
  have intermediate := probability.concat (projectedValues.concat (later.concat join))
  obtain ⟨out, matmul, _, value⟩ := CandidateOutputProjection.execute M limits joined rows
    (keep intermediate (by decide +kernel) outputWeights)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let t := (CandidateOutputStore.evaluate M 65536 out).val
  have finalWrite : Trace (model M) limits (body.drop 519) out t := pin
    ⟨(CandidateOutputStore.evaluate M 65536 out).property,
      CandidateOutputStore.safe M 65536 out limits (by decide +kernel) (by decide) (by decide +kernel)⟩
    (CandidateOutputStore.source.trans (show (body.drop 519).take 4 = body.drop 519 from rfl))
  have at390 := concatenate_prefix (body := body) (offset := 352) (count := 38) scores probability
  have at394 := concatenate_prefix (body := body) (offset := 390) (count := 4) at390 projectedValues
  have at506 := concatenate_prefix (body := body) (offset := 394) (count := 112) at394 later
  have at511 := concatenate_prefix (body := body) (offset := 506) (count := 5) at506 join
  have at519 := concatenate_prefix (body := body) (offset := 511) (count := 8) at511 matmul
  exact ⟨t, concatenate_tail (body := body) (offset := 519) at519 finalWrite,
    CandidateOutputStore.words M 65536 out value (by decide)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateExecution

