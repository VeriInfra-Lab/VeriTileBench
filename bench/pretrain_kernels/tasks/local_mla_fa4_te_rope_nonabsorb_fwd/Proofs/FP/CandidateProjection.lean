import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 17000000

private abbrev sourceBody :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev donorBounds := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev names := CandidateProjectionSource.names

structure Inputs (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))
  queryGain : MemoryAs s "parameter1" 256 (fun _ => fp zero32)
  queryHeads : MemoryAs s "parameter2" 393216 (fun i => fp (queryHeads i))
  keyProjection : MemoryAs s "parameter3" 163840 (fun i => fp (keyProjection i))
  keyGain : MemoryAs s "parameter4" 256 (fun _ => fp zero32)
  keyHeads : MemoryAs s "parameter5" 524288 (fun i => fp (keyHeads i))
  outputWeights : MemoryAs s "parameter6" 524288 (fun _ => fp zero32)

structure Prepared (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  normalizedKey : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf one16)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem donor_binding : (candidate0.surfaceBody ++
      candidate1.surfaceBody ++
      candidate2.surfaceBody ++
      candidate3.surfaceBody ++
      candidate4.surfaceBody ++
      candidate5.surfaceBody ++
      candidate6.surfaceBody ++
      candidate7.surfaceBody ++
      candidate8.surfaceBody ++
      candidate9.surfaceBody ++
      candidate10.surfaceBody ++
      candidate11.surfaceBody ++
      candidate12.surfaceBody ++
      candidate13.surfaceBody ++
      candidate14.surfaceBody ++
      candidate15.surfaceBody ++
      candidate16.surfaceBody ++
      candidate17.surfaceBody ++
      candidate18.surfaceBody ++
      candidate19.surfaceBody ++
      candidate20.surfaceBody ++
      candidate21.surfaceBody ++
      candidate22.surfaceBody ++
      candidate23.surfaceBody ++
      candidate24.surfaceBody ++
      candidate25.surfaceBody ++
      candidate26.surfaceBody ++
      candidate27.surfaceBody ++
      candidate28.surfaceBody ++
      candidate29.surfaceBody ++
      candidate30.surfaceBody ++
      candidate31.surfaceBody ++
      candidate32.surfaceBody ++
      candidate33.surfaceBody ++
      candidate34.surfaceBody) = sourceBody.take 186 := rfl

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (SourceLayout.candidate.take 186) s t ∧
      Prepared t := by
  let m := profile (withSincos rest)
  let source := relabel names.symm s
  have operands : Inputs source :=
    ⟨source_memory (names := names) (by decide +kernel) input.tokens,
      source_memory (names := names) (by decide +kernel) input.queryProjection,
      source_memory (names := names) (by decide +kernel) input.queryGain,
      source_memory (names := names) (by decide +kernel) input.queryHeads,
      source_memory (names := names) (by decide +kernel) input.keyProjection,
      source_memory (names := names) (by decide +kernel) input.keyGain,
      source_memory (names := names) (by decide +kernel) input.keyHeads,
      source_memory (names := names) (by decide +kernel) input.outputWeights⟩
  obtain ⟨a, ra, gq, gk, hq, wk, hk, wo, rawQ, token⟩ :=
    candidate_chunk0 m donorBounds witness_fits source operands.tokens operands.queryProjection
      operands.queryGain operands.queryHeads operands.keyProjection operands.keyGain
      operands.keyHeads operands.outputWeights
  obtain ⟨b, rb, rawQ, gainQ, headsQ, weightK, gainK, headsK, weightO, token⟩ :=
    candidate_chunk1 m donorBounds witness_fits a gq gk hq wk hk wo rawQ token
  obtain ⟨c, rc, query, weightK, gainK, headsK, weightO, token⟩ :=
    candidate_chunk2 m donorBounds witness_fits b rawQ gainQ headsQ weightK gainK headsK weightO token
  obtain ⟨d, rd, query, key, normalized, heads, output⟩ :=
    candidate_chunk3 m donorBounds witness_fits c query weightK gainK headsK weightO token
  have oldTrace : Trace (backend rest) donorBounds (sourceBody.take 186) source d := by
    rw [← donor_binding]
    simpa only [List.append_assoc] using ra.concat (rb.concat (rc.concat rd))
  have ran := CandidateProjectionSource.transport (backend rest) s d oldTrace
  exact ⟨relabel names d, ran,
    target_memory (names := names) (by decide +kernel) query,
    target_memory (names := names) (by decide +kernel) key,
    target_memory (names := names) (by decide +kernel) normalized,
    target_memory (names := names) (by decide +kernel) heads,
    target_memory (names := names) (by decide +kernel) output⟩

#axiomsClean donor_binding
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateProjection
