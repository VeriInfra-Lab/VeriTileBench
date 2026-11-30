import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessFront
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessAbsorbedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidatePrepared

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionInputs (Inputs)
open ProjectionPrelude (bounds bind_trace write_frame keep)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

structure Prepared (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 WitnessAbsorbedQuery.outputWord
  keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf queryWord)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWord else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem source :
    local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 256 ++
      (local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 256).take 4 =
    local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 260 := rfl

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 260)
      s t ∧ Prepared t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepared, data⟩ := WitnessFront.candidate rest s incoming
  obtain ⟨t, dot, absorbed, dotSaved⟩ := WitnessAbsorbedQuery.execute M bounds p
    data.query data.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dotFrame : Frames [("candidate_vbmm",1048576)] p t := write_frame dotSaved
  exact ⟨t, bind_trace (prepared.concat dot) source,
    ⟨keep dotFrame (by decide) data.queryRotation,
     keep dotFrame (by decide) data.keyRotation, absorbed,
     keep dotFrame (by decide) data.keyLatent,
     keep dotFrame (by decide) data.keyHeads,
     keep dotFrame (by decide) data.outputWeights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessCandidatePrepared
