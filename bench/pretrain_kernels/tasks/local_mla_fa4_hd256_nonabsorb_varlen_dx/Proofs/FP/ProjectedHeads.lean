import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateRotationFull
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.PackedWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateAttentionInput
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ProjectedHeads
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd
open ReferenceProbabilities (machine)
noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 17500000
private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
private abbrev part (offset count : Nat) := (body.drop offset).take count
structure Packed (s : State Word) : Prop where
  query : PackedWords.ScoreWords s "candidate_vcat_6" Bool.true
  key : PackedWords.ScoreWords s "candidate_vcat_7" Bool.false
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  output : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  normalized : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16)

theorem execute (rest : Algebra Word) (s : State Word) (prepared : ProjectionPrefix.Prepared "candidate_" s)
    (cos : FiniteMemory s "candidate_vto_copy_14" 8192) (sin : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits (part 144 194) s t ∧ Packed t := by
  let g := GeometryBackend.geometricInput rest
  let M := primitive g
  obtain ⟨a, project, queryWords⟩ := local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryProjection.candidate g s prepared
  have afterQuery : ProjectionPrefix.Prepared "candidate_" a :=
    ⟨keep project (by decide +kernel) prepared.tokens,
      keep project (by decide +kernel) prepared.queryWeights,
      keep project (by decide +kernel) prepared.queryNorm,
      keep project (by decide +kernel) prepared.queryHeads,
      keep project (by decide +kernel) prepared.keyWeights,
      keep project (by decide +kernel) prepared.keyNorm,
      keep project (by decide +kernel) prepared.keyHeads,
      keep project (by decide +kernel) prepared.outputWeights⟩
  obtain ⟨b, keyNorm, rawKey, norm⟩ := KeyNormalization.candidate g a afterQuery
  have front := project.concat keyNorm
  obtain ⟨c, rotated, qzero, kzero⟩ := CandidateRotationFull.execute g b (keep keyNorm (by decide +kernel) queryWords)
    rawKey (finite_keep front (by decide +kernel) cos) (finite_keep front (by decide +kernel) sin)
  have keyNormC := keep rotated (by decide +kernel) norm
  have savedHeads := keep (front.concat rotated) (by decide +kernel) prepared.keyHeads
  obtain ⟨e, keys, _, keyWords⟩ := CandidateMatrix.executeWordsCandidate49 M limits c keyNormC savedHeads
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v, vals, _, valueWords⟩ := CandidateMatrix.executeWordsCandidate50 M limits e
    (keep keys (by decide +kernel) keyNormC) (keep keys (by decide +kernel) savedHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have products := keys.concat vals
  obtain ⟨t, pack, q, k⟩ := PackedWords.execute M v
    (keep (keyNorm.concat (rotated.concat products)) (by decide +kernel) queryWords)
    (keep vals (by decide +kernel) keyWords) (zero_keep products (by decide +kernel) qzero)
    (zero_keep products (by decide +kernel) kzero)
  have tail := rotated.concat (products.concat pack)
  have run := front.concat tail
  exact ⟨t, pin run (by rfl), ⟨q, k, keep pack (by decide +kernel) valueWords,
    keep run (by decide +kernel) prepared.outputWeights, keep tail (by decide +kernel) norm⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ProjectedHeads
