import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ProbabilityCastSource.Cast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Bridge
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.ScaleAndKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceBackwardSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceWeightSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceGradientPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDotWord
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.JoinKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWrite

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceTail

open VeriTile Triton FP.Structural RegisterRenaming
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

open local_mla_fa4_nonabsorb_wgrad

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

private abbrev body := local_mla_fa4_nonabsorb_wgrad.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
private abbrev middle := ReferenceBackwardSource.names
private abbrev weight := ReferenceWeightSource.names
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
    (known : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) limits (slice body 318 45) s t ∧ t.mem "vbmm_4" 0 = nan := by
  let seed := relabel middle.symm s
  let M := arithmetic rest
  obtain ⟨a, bridge⟩ := local_mla_fa4_absorb_dx.ReferenceBackwardBridge.execute rest seed
  have start : seed.mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem middle.symm s "vsoftmax" 0).trans known
  have prob := (preserved M "vsoftmax" 0 _ (by decide +kernel) seed a bridge.ran).trans start
  obtain ⟨b, differentiated, d⟩ := local_mla_fa4_absorb_dx.ReferenceSoftmaxAdjoint.execute rest a prob
  obtain ⟨c, scaled, k⟩ := local_mla_fa4_absorb_dx.ReferenceTailScale.execute rest b d
  obtain ⟨t, dot, seen⟩ := local_mla_fa4_absorb_dx.ReferenceHeadDotWord.execute (machine rest) c k
  have donor := pin (bridge.concat (differentiated.concat (pin (scaled.concat dot) scale_layout)))
    (middle_layout ReferenceBackwardSource.donorBody)
  exact ⟨relabel middle t, middle_transport M s t donor, (relabel_mem middle t "vbmm_4" 0).trans seen⟩

private theorem output_layout :
    slice ReferenceWeightSource.donorBody 388 8 ++ slice ReferenceWeightSource.donorBody 396 4 =
      slice ReferenceWeightSource.donorBody 388 12 := rfl

private theorem written_layout : slice body 363 5 ++ slice body 368 12 = body.drop 363 := rfl

attribute [local irreducible] local_mla_fa4_nonabsorb_wgrad.Kernels.original relabel in
private theorem output (rest : Algebra Word) (s : State Word) (known : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (body.drop 363) s t ∧ t.mem "out" 0 = nan := by
  let M := arithmetic rest
  have seed : (relabel middle.symm s).mem "vbmm_4" 0 = nan :=
    (relabel_mem middle.symm s "vbmm_4" 0).trans known
  obtain ⟨a, joinRun, packed⟩ := local_mla_fa4_absorb_dx.ReferenceDense.Stage473.execute_nan
    rest (relabel middle.symm s) seed
  let b := relabel middle a
  have joined := ReferenceBackwardSource.Join.transport M s a joinRun
  have atProjection : (relabel weight.symm b).mem "vcat_5" 0 = nan :=
    (relabel_mem weight.symm b "vcat_4" 0).trans ((relabel_mem middle a "vcat_4" 0).trans packed)
  obtain ⟨c, projection, result⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceWeightProjectionWord.execute
    (machine rest) (relabel weight.symm b) atProjection
  obtain ⟨t, final, seen⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceWrite.execute rest c result
  have ready := ReferenceWeightSource.Output.transport M b t (pin (projection.concat final) output_layout)
  exact ⟨relabel weight t, pin (joined.concat ready) written_layout, (relabel_mem weight t "out" 0).trans seen⟩

private theorem tail_layout :
    slice body 313 5 ++ (slice body 318 45 ++ body.drop 363) = body.drop 313 := rfl

attribute [local irreducible] relabel local_mla_fa4_nonabsorb_wgrad.Kernels.original in
/-- Reference stages after softmax, under the donor's buffer names and limits. -/
theorem execute (rest : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) limits (body.drop 313) s t ∧ t.mem "out" 0 = nan := by
  let M := arithmetic rest
  let castNames := ProbabilityCastSource.names
  let a := s
  obtain ⟨p, narrow⟩ := DonorProbabilityCast.execute rest (relabel castNames.symm a)
  let b := relabel castNames p
  have cast := ProbabilityCastSource.Cast.transport M a p narrow
  have saved : b.mem "vsoftmax" 0 = fp nan32 :=
    (preserved M "vsoftmax" 0 _ (by decide +kernel) a b cast.ran).trans probability
  obtain ⟨c, backward, key⟩ := gradient rest b saved
  obtain ⟨t, written, seen⟩ := output rest c key
  exact ⟨t, pin (cast.concat (backward.concat written)) tail_layout, seen⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceTail
