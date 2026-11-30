import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.CandidateRotaryAndAbsorption

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (Inputs bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

structure Prepared (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem source :
    Kernels.candidate.surfaceBody.take 186 ++ (((Kernels.candidate.surfaceBody.drop 186).take 35) ++
      (((Kernels.candidate.surfaceBody.drop 221).take 35) ++ ((Kernels.candidate.surfaceBody.drop 256).take 4))) =
        Kernels.candidate.surfaceBody.take 260 := rfl

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (Kernels.candidate.surfaceBody.take 260)
      s t ∧ Prepared t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepared, data⟩ := CandidateProjection.execute rest s incoming
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.candidate rest p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.candidate rest q
    (keep queryFrame (by decide) data.latent)
  let rotations := queryFrame.append keyFrame
  obtain ⟨t, dot, absorbed, dotSaved⟩ := AbsorbedQuery.execute M bounds k
    (keep rotations (by decide) data.query) (keep rotations (by decide) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dotFrame : Frames [("candidate_vbmm",1048576)] k t := write_frame dotSaved
  let frame := rotations.append dotFrame
  refine ⟨t, bind_trace (prepared.concat (queryRun.concat (keyRun.concat dot))) source, ?_⟩
  exact
    { queryRotation := keep (keyFrame.append dotFrame) (by decide) query
      keyRotation := keep dotFrame (by decide) key
      absorbedQuery := absorbed
      keyLatent := keep frame (by decide) data.normalized
      keyHeads := keep frame (by decide) data.keyHeads
      outputWeight := keep frame (by decide) data.outputWeight }

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.CandidateRotaryAndAbsorption
