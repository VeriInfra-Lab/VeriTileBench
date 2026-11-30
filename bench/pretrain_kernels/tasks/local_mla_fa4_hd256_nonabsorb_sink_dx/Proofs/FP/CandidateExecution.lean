import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.HeadTailSource.Heads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.HeadTailSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.HeadTailSource.KeyRms
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.HeadTailSource.QueryRms
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.CandidateJoins
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.GradientContinuation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord keyWord one16 sixteen16 sixteen32 inverse16 headLane headLane32 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input Prepared)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 14000000

open local_mla_fa4_hd256_absorb_dx
open Arithmetic (withBf16Add withBf16Negate)
open HeadTailSource (names slice former limits targetBody donorBody)

private theorem donorBody_layout : slice donorBody 533 24 ++ (slice donorBody 557 105 ++ (slice donorBody 662 84 ++ slice donorBody 746 96)) = slice donorBody 533 309 := rfl
private theorem targetBody_layout : slice targetBody 573 24 ++ (slice targetBody 597 105 ++ (slice targetBody 702 84 ++ slice targetBody 786 96)) = slice targetBody 573 309 := rfl

private theorem binding : ProgramCorrespondence names (slice donorBody 533 309) (slice targetBody 573 309) :=
  donorBody_layout ▸ targetBody_layout ▸
    HeadTailSource.join HeadTailSource.Heads.correspondence (HeadTailSource.join HeadTailSource.Rotary.correspondence
      (HeadTailSource.join HeadTailSource.KeyRms.correspondence HeadTailSource.QueryRms.correspondence))

private theorem bounded (M : Algebra Word) :
    FP.AbsorbCandidateBounds.Transfers M former (sourceBounds names limits) (slice donorBody 533 309) :=
  donorBody_layout ▸ FP.AbsorbCandidateBounds.append (HeadTailSource.Heads.bounded M)
    (FP.AbsorbCandidateBounds.append (HeadTailSource.Rotary.bounded M)
      (FP.AbsorbCandidateBounds.append (HeadTailSource.KeyRms.bounded M) (HeadTailSource.QueryRms.bounded M)))

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (GradientModel.candidate rest) limits targetBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 0 = bf plus16 := by
  let base := withBf16Negate (GradientModel.withLiterals rest)
  obtain ⟨s, front, ready⟩ := CandidateJoins.execute base job
  have initial : Trace (GradientModel.candidate rest) limits (targetBody.take 573) _ s :=
    Eq.mpr (congrArg (fun M => Trace M limits (targetBody.take 573) _ s) (BackendAgreement.gradient_model rest)) front
  let seed := relabel names.symm s
  have inputs : local_mla_fa4_hd256_nonabsorb_dx.GradientContinuation.Heads seed :=
    ⟨⟨source_memory (names := names) (source := "candidate_vto_copy_16") (by decide +kernel) ready.wide.raw.queryRaw,
      source_memory (names := names) (source := "candidate_vrsqrt") (by decide +kernel) ready.wide.raw.queryInverse,
      source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) ready.wide.raw.keyRaw,
      source_memory (names := names) (source := "candidate_vrsqrt_1") (by decide +kernel) ready.wide.raw.keyInverse,
      source_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel) ready.wide.prepared.queryWeights,
      source_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel) ready.wide.prepared.queryNorm,
      source_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel) ready.wide.prepared.queryHeads,
      source_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel) ready.wide.prepared.keyWeights,
      source_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel) ready.wide.prepared.keyNorm,
      source_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel) ready.wide.prepared.keyHeads⟩,
      source_memory (names := names) (source := "candidate_vadd_8") (by decide +kernel) ready.value,
      source_memory (names := names) (source := "candidate_vadd_9") (by decide +kernel) ready.key,
      source_memory (names := names) (source := "candidate_vadd_10") (by decide +kernel) ready.query⟩
  obtain ⟨t, donor, observed⟩ := local_mla_fa4_hd256_nonabsorb_dx.GradientContinuation.execute rest seed inputs
  have tail := HeadTailSource.transfer (GradientModel.candidate rest) _ _ s t binding (bounded _) donor
  have port : names.regions.symm "out" = "out" := by decide +kernel
  exact ⟨_, pin (initial.concat tail) (by rfl), (port ▸ relabel_mem names t "out" 0).trans observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateExecution
