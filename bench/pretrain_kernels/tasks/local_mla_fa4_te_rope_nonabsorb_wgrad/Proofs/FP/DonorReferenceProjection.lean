import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorReferenceProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalMask

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceProjection

open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (primitive backend withSincos)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 30000000
attribute [local irreducible] Transfers

private abbrev body := local_mla_fa4_te_rope_nonabsorb_fwd.SourceLayout.reference
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev maskDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev names := DonorReferenceProjectionSource.names

structure Prepared (s : State Word) : Prop where
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryProjection : MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyProjection : MemoryAs s "vto_copy_3" 163840 (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "vto_copy_4" 256 (fun _ => bf one16)
  keyHeads : MemoryAs s "vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

private theorem projection_tail :
    (original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody ++
     original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++
     original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++
     original27.surfaceBody ++ original28.surfaceBody ++ original29.surfaceBody ++
     original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++
     original33.surfaceBody ++ original34.surfaceBody ++ original35.surfaceBody ++
     original36.surfaceBody ++ original37.surfaceBody) = (donor.drop 89).take 114 := rfl

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (data : Prepared s) :
    ∃ t, Trace (backend (withKeyWidth rest)) limits ((body.drop 158).take 114) s t ∧
      ReferenceRotation.Projected t := by
  let P := AngleWords.profile (withKeyWidth (withSincos rest))
  let M := backend (withKeyWidth rest)
  let start := relabel names.symm s
  obtain ⟨a, r₁, tk, mask, q, k, kg, kh, ow⟩ := original_chunk2 P bounds witness_fits start
    (source_memory (names := names) (by decide +kernel) data.tokens)
    (source_memory (names := names) (by decide +kernel) data.mask)
    (source_memory (names := names) (by decide +kernel) data.queryProjection)
    (source_memory (names := names) (by decide +kernel) data.queryGain)
    (source_memory (names := names) (by decide +kernel) data.queryHeads)
    (source_memory (names := names) (by decide +kernel) data.keyProjection)
    (source_memory (names := names) (by decide +kernel) data.keyGain)
    (source_memory (names := names) (by decide +kernel) data.keyHeads)
    (source_memory (names := names) (by decide +kernel) data.outputWeight)
  obtain ⟨t, r₂, mask, qh, kl, kv, ow⟩ := original_chunk3 P bounds witness_fits a tk mask q k kg kh ow
  have ran : Trace M bounds ((donor.drop 89).take 114) start t := by
    rw [← projection_tail]
    simpa only [List.append_assoc] using r₁.concat r₂
  have executed := DonorReferenceProjectionSource.execute M s t ran
  exact ⟨relabel names t, executed,
    ⟨target_memory (names := names) (by decide +kernel) mask,
     target_memory (names := names) (by decide +kernel) qh,
     target_memory (names := names) (by decide +kernel) kl,
     target_memory (names := names) (by decide +kernel) kv,
     target_memory (names := names) (by decide +kernel) ow⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceProjection
