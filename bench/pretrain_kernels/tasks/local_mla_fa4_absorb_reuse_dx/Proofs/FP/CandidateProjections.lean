import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateOutputAdjointSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateHeadJoinSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateHeadPacking

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateProjections

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateOutputAdjointSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12000000

abbrev Previous := local_mla_fa4_absorb_dx.CandidateProjections.InputGradient
abbrev Upstream := local_mla_fa4_absorb_dx.CandidateProjections.Gradient

abbrev HeadWords (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 393216 (fun i =>
    bf (headLane query (decide (i % 192 = 0))))

abbrev Values (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)

structure Ready (s : State Word) : Prop where
  query : HeadWords s "candidate_vcat_4" Bool.true
  key : HeadWords s "candidate_vcat_5" Bool.false
  upstream : Upstream s
  value : Values s

private abbrev projection := CandidateOutputAdjointSource.names
private abbrev packing := CandidateHeadJoinSource.names

private theorem setup {s : State Word} (input : CandidatePreparation.Setup s) :
    CandidatePreparation.Setup (relabel projection.symm s) :=
  ⟨source_memory (names := projection) (by decide +kernel) input.queryHeads,
    source_memory (names := projection) (by decide +kernel) input.queryRotary,
    source_memory (names := projection) (by decide +kernel) input.latentKey,
    source_memory (names := projection) (by decide +kernel) input.rawKey,
    source_memory (names := projection) (by decide +kernel) input.keyRotary,
    source_memory (names := projection) (by decide +kernel) input.keyWeight,
    source_memory (names := projection) (by decide +kernel) input.outputWeight⟩

private theorem layout : slice targetBody 462 16 ++ slice targetBody 478 10 = slice targetBody 462 26 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidatePreparation.Setup s)
    (cotangent : Previous s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 462 26) s t ∧ Ready t := by
  let M := backend rest
  let engine := witnessRest (withKeyWidth (argument rest))
  obtain ⟨a, raw, upstream, keys, values⟩ := local_mla_fa4_absorb_dx.CandidateProjections.execute
    engine (relabel projection.symm s) (setup input)
    (source_memory (names := projection) (by decide +kernel) cotangent)
  let b := relabel projection a
  have projected := CandidateOutputAdjointSource.Projection.transport M s a raw
  have keyData : MemoryAs b "candidate_vbmm_4" 262144
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i live
    have row : i % 1024 % 128 = i % 128 := by omega
    have cell := target_memory (names := projection) (target := "candidate_vbmm_4")
      (by decide +kernel) keys i live
    simpa only [CandidateKeyValue.Key.outputWord, row] using cell
  obtain ⟨t, packed, query, key⟩ := CandidateHeadPacking.execute engine (relabel packing.symm b)
    (source_memory (names := packing) (by decide +kernel) (keep projected (by decide +kernel) input.queryHeads))
    (source_memory (names := packing) (by decide +kernel) keyData)
    (source_memory (names := packing) (by decide +kernel) (keep projected (by decide +kernel) input.queryRotary))
    (source_memory (names := packing) (by decide +kernel) (keep projected (by decide +kernel) input.keyRotary))
  have joined := CandidateHeadJoinSource.Pack.transport M b t packed
  exact ⟨relabel packing t, pin (projected.concat joined) layout,
    ⟨target_memory (names := packing) (by decide +kernel) query,
      target_memory (names := packing) (by decide +kernel) key,
      keep joined (by decide +kernel) (target_memory (names := projection) (by decide +kernel) upstream),
      keep joined (by decide +kernel) (target_memory (names := projection) (by decide +kernel) values)⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateProjections
