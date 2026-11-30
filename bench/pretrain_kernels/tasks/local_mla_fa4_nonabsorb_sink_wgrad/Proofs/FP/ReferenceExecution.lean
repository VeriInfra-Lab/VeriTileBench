import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceKeySource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceKeySource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWrite
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDotWord
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.JoinKey

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev names := ReferenceKeySource.names
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem layout :
    slice 374 5 ++ (slice 379 4 ++ (slice 383 5 ++ (slice 388 8 ++ slice 396 4))) = body.drop 374 := rfl

attribute [local irreducible] Kernels.original relabel in
private theorem output (rest : Algebra Word) (s : State Word) (start : s.mem "vto_copy_26" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (body.drop 374) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, scale, scaled⟩ := ReferenceTailScale.execute rest s start
  have atKey : (relabel names.symm a).mem "vmul_20" 0 = nan :=
    (relabel_mem names.symm a "vmul_21" 0).trans scaled
  obtain ⟨b, dot, key⟩ := local_mla_fa4_absorb_dx.ReferenceHeadDotWord.execute
    (machine rest) (relabel names.symm a) atKey
  let c := relabel names b
  have keyRun := ReferenceKeySource.Key.transport (arithmetic rest) a b dot
  have atJoin : (relabel names.symm c).mem "vbmm_4" 0 = nan :=
    (relabel_mem names.symm c "vbmm_4" 0).trans ((relabel_mem names b "vbmm_4" 0).trans key)
  obtain ⟨d, joined, packed⟩ := local_mla_fa4_absorb_dx.ReferenceDense.Stage473.execute_nan
    rest (relabel names.symm c) atJoin
  let e := relabel names d
  have joinRun := ReferenceKeySource.Join.transport (arithmetic rest) c d joined
  have first : e.mem "vcat_5" 0 = nan :=
    (relabel_mem names d "vcat_4" 0).trans packed
  obtain ⟨f, projection, weight⟩ := ReferenceWeightProjectionWord.execute (machine rest) e first
  obtain ⟨t, written, result⟩ := ReferenceWrite.execute rest f weight
  exact ⟨t, pin (scale.concat (keyRun.concat (joinRun.concat (projection.concat written)))) layout, result⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, first, known⟩ := ReferenceGradient.execute rest s input
  obtain ⟨t, last, result⟩ := output rest a known
  exact ⟨t, concatenate_tail (body := body) (offset := 374) first last, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceExecution
