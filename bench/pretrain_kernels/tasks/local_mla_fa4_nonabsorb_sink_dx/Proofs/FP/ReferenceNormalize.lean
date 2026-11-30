import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkTailSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal59OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceNormalize

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp nan16 weight16 FirstHeadRows witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity nan32)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution (one_write)
open local_mla_fa4_nonabsorb_sink_fwd
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000
attribute [local irreducible] List.finRange TileShape.allIndices

structure Capacity (limits : RegionName → Nat) : Prop where
  scores : 262144 ≤ limits "vadd_6"
  sink : 8 ≤ limits "vto_copy_14"
  concatenated : 264192 ≤ limits "vcat_4"
  widened : 264192 ≤ limits "vto_copy_22"
  probabilities : 264192 ≤ limits "vsoftmax"
  narrowed : 264192 ≤ limits "vto_copy_23"

private abbrev primitive (rest : Algebra Word) : Algebra Word :=
  projectionRest (witnessRest (SinkPreparation.literalRest rest))

private theorem at_source {bounds : RegionName → Nat} {M : Algebra Word} {code source : List ComputeStmt}
    {s t : State Word} (proof : Trace M bounds code s t) (same : code = source) :
    Trace M bounds source s t := same ▸ proof

private theorem attach {bounds : RegionName → Nat} {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (port : RegionName) (n : Nat) (P : State Word → Prop)
    (proof : Trace M bounds code s t) (word : P t) (frame : Frames [(port,n)] s t) :
    ∃ t, Trace M bounds code s t ∧ P t ∧ Frames [(port,n)] s t :=
  ⟨t,proof,word,frame⟩

attribute [local irreducible] SinkConcatenation.runOriginal in
private theorem concatenate (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 307).take 5) s t ∧
      (MemoryAs t "vcat_4" 264192 (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16))) ∧ Frames [("vcat_4",264192)] s t := by
  let next := SinkConcatenation.runOriginal (SinkPreparation.model rest) 264192 s
  have executed : Trace (SinkPreparation.model rest) bounds (SinkConcatenation.originalCode 264192).surfaceBody s next.val :=
    ⟨next.property, SinkConcatenation.safeOriginal (SinkPreparation.model rest) 264192 s bounds limits.scores limits.sink limits.concatenated⟩
  have joined : Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 307).take 5) s next.val :=
    at_source executed (by
      rw [SinkTailSource.original_concat]
      rfl)
  have words : MemoryAs next.val "vcat_4" 264192 (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16)) :=
    SinkLogits.original_concatenation rest s scores sinks
  have fs : Frames [("vcat_4",264192)] s next.val :=
    one_write (SinkConcatenation.frameOriginal (SinkPreparation.model rest) 264192 s)
  exact attach "vcat_4" 264192 (fun t => MemoryAs t "vcat_4" 264192 (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16))) joined words fs

attribute [local irreducible] SinkWidening.runOriginal in
private theorem widen (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word)
    (input : MemoryAs s "vcat_4" 264192 (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16))) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 312).take 5) s t ∧
      (MemoryAs t "vto_copy_22" 264192 (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity))) ∧ Frames [("vto_copy_22",264192)] s t := by
  let next := SinkWidening.runOriginal rest 264192 s
  have executed : Trace (SinkPreparation.model rest) bounds (SinkWidening.originalCode 264192).surfaceBody s next.val :=
    ⟨next.property, SinkWidening.safeOriginal rest 264192 s bounds (Nat.le_refl _) limits.concatenated limits.widened⟩
  have joined : Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 312).take 5) s next.val :=
    at_source executed (by
      rw [SinkTailSource.original_widen]
      rfl)
  have words : MemoryAs next.val "vto_copy_22" 264192 (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity)) :=
    SinkLogits.original_widening rest s input
  have fs : Frames [("vto_copy_22",264192)] s next.val :=
    one_write (SinkWidening.frameOriginal rest 264192 s)
  exact attach "vto_copy_22" 264192 (fun t => MemoryAs t "vto_copy_22" 264192 (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity))) joined words fs

private def StageReadback (M : Algebra Word) (bounds : RegionName → Nat) (source : List ComputeStmt) (s : State Word)
    (port : RegionName) (width : Nat) (P : State Word → Prop) : Prop :=
  ∃ t, Trace M bounds source s t ∧ P t ∧ Frames [(port,width)] s t

attribute [local irreducible] SinkSoftmaxStages.runOriginal in
private theorem softmax_at (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word) (rows : Nat)
    (fits : rows ≤ bounds "vsoftmax")
    (P : State Word → Prop)
    (words : P (SinkSoftmaxStages.runOriginal rest rows s).val)
    {source : List ComputeStmt} (pinned : (SinkSoftmaxStages.originalCode rows).surfaceBody = source) :
    StageReadback (SinkPreparation.model rest) bounds source s "vsoftmax" rows P := by
  unfold StageReadback
  let result := SinkSoftmaxStages.runOriginal rest rows s
  have traced : Trace (SinkPreparation.model rest) bounds (SinkSoftmaxStages.originalCode rows).surfaceBody s result.val :=
    ⟨result.property, SinkSoftmaxStages.safeOriginal rest rows s bounds limits.widened fits⟩
  have frame : Frames [("vsoftmax",rows)] s result.val :=
    one_write (SinkSoftmaxStages.frameOriginal rest rows s)
  exact ⟨result.val, at_source traced pinned, words, frame⟩

private theorem softmax_code : (SinkSoftmaxStages.originalCode 264192).surfaceBody = ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 317).take 11) :=
  SinkTailSource.original_softmax.trans (by rfl)

attribute [local irreducible] SinkSoftmaxStages.runOriginal local_mla_fa4_nonabsorb_sink_fwd.Kernels.original in
private theorem softmax (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word)
    (input : MemoryAs s "vto_copy_22" 264192 (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity))) :
    StageReadback (SinkPreparation.model rest) bounds ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 317).take 11)
      s "vsoftmax" 264192 (fun t => MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32)) := by
  have words := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability.original_memory rest 264192 s input
  exact softmax_at (source := ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 317).take 11)) rest bounds limits s 264192
    limits.probabilities (fun t => MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32)) words softmax_code

attribute [local irreducible] runOriginal59 in
private theorem narrow_at (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word) (width : Nat)
    (fits : width ≤ 264192) (P : State Word → Prop)
    (observed : P (runOriginal59 (primitive rest) width s).val)
    {source : List ComputeStmt} (pin : (widthOriginal59 width).surfaceBody = source) :
    StageReadback (SinkPreparation.model rest) bounds source s "vto_copy_23" width P := by
  unfold StageReadback
  let next := runOriginal59 (primitive rest) width s
  have ran : Trace (SinkPreparation.model rest) bounds (widthOriginal59 width).surfaceBody s next.val :=
    ⟨next.property, safeOriginal59 (primitive rest) width s bounds limits.probabilities fits (fits.trans limits.narrowed)⟩
  have frame : Frames [("vto_copy_23",width)] s next.val :=
    one_write (frameOriginal59 (primitive rest) width s)
  exact ⟨next.val,at_source ran pin,observed,frame⟩

private theorem narrow_code :
    (widthOriginal59 264192).surfaceBody = (local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 328).take 5 :=
  widthOriginal59_exact.trans (by rfl)

attribute [local irreducible] runOriginal59 local_mla_fa4_nonabsorb_sink_fwd.Kernels.original in
private theorem narrow (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word)
    (input : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    StageReadback (SinkPreparation.model rest) bounds ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 328).take 5)
      s "vto_copy_23" 264192 (fun t => MemoryAs t "vto_copy_23" 264192 (fun _ => bf nan16)) := by
  have words : MemoryAs (runOriginal59 (primitive rest) 264192 s).val "vto_copy_23" 264192 (fun _ => bf nan16) :=
    stageWordsOriginal59 (primitive rest) 264192 s (Nat.le_refl _) input
  exact narrow_at (source := ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 328).take 5))
    rest bounds limits s 264192 (Nat.le_refl _) (fun t => MemoryAs t "vto_copy_23" 264192 (fun _ => bf nan16)) words narrow_code

def writes : List (RegionName × Nat) := [("vcat_4",264192), ("vto_copy_22",264192), ("vsoftmax",264192), ("vto_copy_23",264192)]

theorem execute (rest : Algebra Word) (bounds : RegionName → Nat) (limits : Capacity bounds)
    (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 307).take 26) s t ∧
      (MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32)) := by
  obtain ⟨a,ran0,cat,fs0⟩ := concatenate rest bounds limits s scores sinks
  obtain ⟨b,ran1,cast,fs1⟩ := widen rest bounds limits a cat
  obtain ⟨c,ran2,prob,fs2⟩ := softmax rest bounds limits b cast
  obtain ⟨t,ran3,words,fs3⟩ := narrow rest bounds limits c prob
  have blocks :
      (((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 307).take 5) ++
        (((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 312).take 5) ++
          (((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 317).take 11) ++
            ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 328).take 5)))) =
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 307).take 26) := rfl
  refine ⟨t, at_source (ran0.concat (ran1.concat (ran2.concat ran3))) blocks, ?_⟩
  exact local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep ran3 (by decide +kernel) prob

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceNormalize
