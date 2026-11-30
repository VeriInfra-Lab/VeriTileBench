import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ProbabilityCastSource.Cast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Bridge
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.ScaleAndKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceGradientPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDotWord
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.JoinKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceGradientSource.SoftmaxGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceDerivative

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_wgrad
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

private abbrev body := local_mla_fa4_nonabsorb_wgrad.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
private abbrev middle := ReferenceBackwardSource.names
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))

private theorem middle_layout (code : List ComputeStmt) :
    slice code 318 21 ++ (slice code 339 15 ++ slice code 354 9) = slice code 318 45 := by
  unfold slice
  rw [← List.drop_drop (i := 15) (j := 339), ← List.take_add]
  rw [← List.drop_drop (i := 21) (j := 318), ← List.take_add]

private theorem middle_transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M ReferenceBackwardSource.former (slice ReferenceBackwardSource.donorBody 318 45)
      (relabel middle.symm s) t) :
    Trace M limits (slice body 318 45) s (relabel middle t) := by
  open ReferenceBackwardSource in
    exact transfer M _ _ s t
      (middle_layout donorBody ▸ middle_layout body ▸
        join Bridge.correspondence (join Derivative.correspondence ScaleAndKey.correspondence))
      (middle_layout donorBody ▸ append (Bridge.bounded M) (append (Derivative.bounded M) (ScaleAndKey.bounded M)))
      ran

private theorem scale_layout :
    slice ReferenceBackwardSource.donorBody 354 5 ++ slice ReferenceBackwardSource.donorBody 359 4 =
      slice ReferenceBackwardSource.donorBody 354 9 := rfl

attribute [local irreducible] relabel local_mla_fa4_nonabsorb_wgrad.Kernels.original in
private theorem gradient (rest : Algebra Word) (s : State Word)
    (known : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) limits (slice body 318 45) s t ∧ t.mem "vbmm_4" 0 = nan := by
  let seed := relabel middle.symm s
  let M := arithmetic rest
  obtain ⟨a, bridge⟩ := local_mla_fa4_absorb_dx.ReferenceBackwardBridge.execute rest seed
  have start : seed.mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem middle.symm s "vsoftmax" 0).trans (known 0 (by decide))
  have prob := (preserved M "vsoftmax" 0 _ (by decide +kernel) seed a bridge.ran).trans start
  obtain ⟨b, differentiated, d⟩ := local_mla_fa4_absorb_dx.ReferenceSoftmaxAdjoint.execute rest a prob
  obtain ⟨c, scaled, k⟩ := local_mla_fa4_absorb_dx.ReferenceTailScale.execute rest b d
  obtain ⟨t, dot, seen⟩ := local_mla_fa4_absorb_dx.ReferenceHeadDotWord.execute (machine rest) c k
  have donor := pin (bridge.concat (differentiated.concat (pin (scaled.concat dot) scale_layout)))
    (middle_layout ReferenceBackwardSource.donorBody)
  exact ⟨relabel middle t, middle_transport M s t donor, (relabel_mem middle t "vbmm_4" 0).trans seen⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (probability : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) ReferenceGradientSource.limits
      (slice ReferenceGradientSource.targetBody 313 50) s t ∧ t.mem "vbmm_4" 0 = nan := by
  let M := arithmetic rest
  let names := ReferenceGradientSource.names
  let seed := relabel names.symm s
  let castNames := ProbabilityCastSource.names
  have prob : MemoryAs seed "vsoftmax" 262144 (fun _ => fp nan32) :=
    source_memory (names := names) (by decide +kernel) probability
  obtain ⟨a, narrow, _⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast.execute
    rest (relabel castNames.symm seed)
    (source_memory (names := castNames) (by decide +kernel) prob)
  let b := relabel castNames a
  have cast := ProbabilityCastSource.Cast.transport M seed a narrow
  have saved : MemoryAs b "vsoftmax" 262144 (fun _ => fp nan32) := fun i inside =>
    (preserved M "vsoftmax" i _ (by decide +kernel) seed b cast.ran).trans (prob i inside)
  obtain ⟨t, backward, word⟩ := gradient rest b saved
  have contiguous : slice body 313 5 ++ slice body 318 45 = slice body 313 50 := rfl
  have old := pin (cast.concat backward) contiguous
  have moved := ReferenceGradientSource.SoftmaxGradient.transport M s t old
  have fixed : names.symm.regions "vbmm_4" = "vbmm_4" := by decide +kernel
  exact ⟨relabel names t, moved, (fixed ▸ relabel_mem names t "vbmm_4" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceDerivative
