import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardPack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidatePacked

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive withSincos)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open StandardPack (Head16)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 20000000

private abbrev src := CandidatePackedSource.donor
private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody

private theorem layout :
    src.take 186 ++ (((src.drop 186).take 25) ++ (((src.drop 211).take 45) ++
      (((src.drop 256).take 45) ++ (((src.drop 301).take 8) ++ ((src.drop 309).take 10))))) =
      src.take 319 := rfl

structure Ready (s : State Word) : Prop where
  queries : Head16 s "candidate_vcat_2" 393216 Bool.true
  keys : Head16 s "candidate_vcat_3" 393216 Bool.false
  values : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)
  weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  normalizedKey : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf one16)

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s) :
    ∃ t, Trace (Models.candidateBackend rest) BufferBounds.bounds (body.take 319) s t ∧ Ready t := by
  let cfg := withKeyWidth (Models.candidateSeed rest)
  let M := primitive cfg
  obtain ⟨a, prelude, data⟩ := CandidateProjection.execute cfg s input
  obtain ⟨b, angle, angles⟩ := StandardAngles.execute (withSincos cfg) a
  obtain ⟨c, rotateQ, qZero, savedAngles⟩ := StandardRotary.query cfg b angles
    (keep angle (by decide +kernel) data.query)
  obtain ⟨d, rotateK, kZero⟩ := StandardRotary.key cfg c savedAngles
    (keep (angle.concat rotateQ) (by decide +kernel) data.key)
  have through := angle.concat (rotateQ.concat rotateK)
  obtain ⟨e, products, keys, values⟩ := CandidateHeadProducts.execute M d
    (keep through (by decide +kernel) data.normalizedKey)
    (keep through (by decide +kernel) data.keyHeads)
  obtain ⟨t, concat, q, k⟩ := StandardPack.concat M e
    (keep (through.concat products) (by decide +kernel) data.query) keys
    (zero_keep (rotateK.concat products) (by decide +kernel) qZero)
    (zero_keep products (by decide +kernel) kZero)
  have afterProjection := through.concat (products.concat concat)
  have trace := pin (prelude.concat (angle.concat (rotateQ.concat (rotateK.concat
    (products.concat concat))))) layout
  have identity (x : State Word) : relabel CandidatePackedSource.names x = x := by cases x <;> rfl
  have before : relabel CandidatePackedSource.names.symm s = s := by cases s <;> rfl
  have moved := CandidatePackedSource.execute (Models.candidateBackend rest) s t (before.symm ▸ trace)
  exact ⟨t, identity t ▸ moved,
    ⟨q,k,keep concat (by decide +kernel) values,
      keep afterProjection (by decide +kernel) data.outputWeights,
      keep afterProjection (by decide +kernel) data.normalizedKey⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidatePacked
