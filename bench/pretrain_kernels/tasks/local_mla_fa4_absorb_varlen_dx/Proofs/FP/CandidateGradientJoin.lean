import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientJoinWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateSegmentGradient (Result)
open GradientPoint

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds


abbrev chunk := (body.drop 926).take 15

private theorem layout :
    ((body.drop 926).take 5) ++ (((body.drop 931).take 5) ++ ((body.drop 936).take 5)) = chunk := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (x : Result .first s) (y : Result .middle s) (z : Result .last s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Joined t := by
  obtain ⟨a, q, queries⟩ := Query.execute rest s x.query y.query z.query
  obtain ⟨b, k, keys⟩ := Key.execute rest a (keep q (by decide +kernel) x.key)
    (keep q (by decide +kernel) y.key) (keep q (by decide +kernel) z.key)
  have joined := q.concat k
  obtain ⟨t, v, values⟩ := Value.execute rest b (keep joined (by decide +kernel) x.value)
    (keep joined (by decide +kernel) y.value) (keep joined (by decide +kernel) z.value)
  exact ⟨t, pin (q.concat (k.concat v)) layout,
    ⟨keep (k.concat v) (by decide +kernel) queries, keep v (by decide +kernel) keys, values⟩⟩

#axiomsClean layout
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin
