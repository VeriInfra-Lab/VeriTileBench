import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate73OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkAttention.Second

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp nan16 weight16 FirstHeadRows witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity nan32)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrefix (bounds)
open RotaryExecution (one_write)
open KeyNormalization (retain_words)
open SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev primitive (rest : Algebra Word) : Algebra Word :=
  projectionRest (witnessRest (SinkPreparation.literalRest rest))

private theorem at_source {M : Algebra Word} {code source : List ComputeStmt}
    {s t : State Word} (proof : Trace M bounds code s t) (same : code = source) :
    Trace M bounds source s t := same ▸ proof

private theorem attach {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (port : RegionName) (n : Nat) (P : State Word → Prop)
    (proof : Trace M bounds code s t) (word : P t) (frame : Frames [(port,n)] s t) :
    ∃ t, Trace M bounds code s t ∧ P t ∧ Frames [(port,n)] s t :=
  ⟨t,proof,word,frame⟩

attribute [local irreducible] SinkWidening.runCandidateSecond in
private theorem widen (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 386).take 5) s t ∧
      (MemoryAs t "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity)) ∧ Frames [("candidate_vto_copy_28",8)] s t := by
  let next := SinkWidening.runCandidateSecond rest 8 s
  have executed : Trace (SinkPreparation.model rest) bounds (SinkWidening.candidateSecondCode 8).surfaceBody s next.val :=
    ⟨next.property, SinkWidening.safeCandidateSecond rest 8 s bounds (Nat.le_refl _) (by decide +kernel) (by decide +kernel)⟩
  have joined : Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 386).take 5) s next.val :=
    at_source executed (by
      rw [SinkWidening.candidateSecond_source]
      rfl)
  have words : MemoryAs next.val "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity) :=
    SinkLogits.second_sink rest s input
  have fs : Frames [("candidate_vto_copy_28",8)] s next.val :=
    one_write (SinkWidening.frameCandidateSecond rest 8 s)
  exact attach "candidate_vto_copy_28" 8 (fun t => MemoryAs t "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity)) joined words fs

private def StageReadback (M : Algebra Word) (source : List ComputeStmt) (s : State Word)
    (port : RegionName) (width : Nat) (P : State Word → Prop) : Prop :=
  ∃ t, Trace M bounds source s t ∧ P t ∧ Frames [(port,width)] s t

attribute [local irreducible] SinkConcatenation.runCandidateSecond in
private theorem concatenate_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ bounds "candidate_vcat_5") (complete : 132096 ≤ rows)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity))
    {source : List ComputeStmt} (pin : (SinkConcatenation.candidateSecondCode rows).surfaceBody = source) :
    StageReadback (SinkPreparation.model rest) source s "candidate_vcat_5" rows
      (fun t => ∀ (g : Fin 8) (j : Fin 129),
        t.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) := by
  unfold StageReadback
  let next := SinkConcatenation.runCandidateSecond (SinkPreparation.model rest) rows s
  have ran : Trace (SinkPreparation.model rest) bounds
      (SinkConcatenation.candidateSecondCode rows).surfaceBody s next.val :=
    ⟨next.property, SinkConcatenation.safeCandidateSecond (SinkPreparation.model rest) rows s bounds
      (by decide +kernel) (by decide +kernel) fit⟩
  have observed := SinkLogits.second_concatenation_at rest rows s complete scores sinks
  have frame := one_write (SinkConcatenation.frameCandidateSecond (SinkPreparation.model rest) rows s)
  exact ⟨next.val, at_source ran pin, observed, frame⟩

private theorem concatenate_code :
    (SinkConcatenation.candidateSecondCode 132096).surfaceBody = ((Kernels.candidate.surfaceBody.drop 391).take 5) :=
  SinkConcatenation.candidateSecond_source.trans (by rfl)

attribute [local irreducible] Kernels.candidate in
private theorem concatenate (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity)) :
    StageReadback (SinkPreparation.model rest) ((Kernels.candidate.surfaceBody.drop 391).take 5)
      s "candidate_vcat_5" 132096 (fun t => ∀ (g : Fin 8) (j : Fin 129),
        t.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :=
  concatenate_at rest s 132096 (by decide +kernel) (Nat.le_refl _) scores sinks concatenate_code

attribute [local irreducible] SinkSoftmaxStages.runCandidateSecond in
private theorem softmax_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fits : rows ≤ bounds "candidate_vsoftmax_1")
    (P : State Word → Prop)
    (words : P (SinkSoftmaxStages.runCandidateSecond rest rows s).val)
    {source : List ComputeStmt} (pinned : (SinkSoftmaxStages.candidateSecondCode rows).surfaceBody = source) :
    StageReadback (SinkPreparation.model rest) source s "candidate_vsoftmax_1" rows P := by
  unfold StageReadback
  let result := SinkSoftmaxStages.runCandidateSecond rest rows s
  have traced : Trace (SinkPreparation.model rest) bounds (SinkSoftmaxStages.candidateSecondCode rows).surfaceBody s result.val :=
    ⟨result.property, SinkSoftmaxStages.safeCandidateSecond rest rows s bounds (by decide +kernel) fits⟩
  have frame : Frames [("candidate_vsoftmax_1",rows)] s result.val :=
    one_write (SinkSoftmaxStages.frameCandidateSecond rest rows s)
  exact ⟨result.val, at_source traced pinned, words, frame⟩

private theorem softmax_code : (SinkSoftmaxStages.candidateSecondCode 132096).surfaceBody = ((Kernels.candidate.surfaceBody.drop 396).take 11) :=
  SinkSoftmaxStages.candidateSecond_source.trans (by rfl)

attribute [local irreducible] SinkSoftmaxStages.runCandidateSecond Kernels.candidate in
private theorem softmax (rest : Algebra Word) (s : State Word)
    (input : ∀ (g : Fin 8) (j : Fin 129),
        s.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :
    StageReadback (SinkPreparation.model rest) ((Kernels.candidate.surfaceBody.drop 396).take 11) s "candidate_vsoftmax_1" 132096
      (fun t => SinkProbability.FirstRows t "candidate_vsoftmax_1" (fun j => fp (VeriTile.Triton.FP.NonAbsorbWideScore.firstProbability j))) := by
  have capacity : 132096 ≤ bounds "candidate_vsoftmax_1" := by decide +kernel
  have words := SinkProbability.second_row_at rest 132096 s (Nat.le_refl _) input
  exact softmax_at (source := ((Kernels.candidate.surfaceBody.drop 396).take 11)) rest s 132096
    capacity (fun t => SinkProbability.FirstRows t "candidate_vsoftmax_1" (fun j => fp (VeriTile.Triton.FP.NonAbsorbWideScore.firstProbability j))) words softmax_code

attribute [local irreducible] runCandidate73 in
private theorem narrow_at (rest : Algebra Word) (s : State Word) (width : Nat)
    (fits : width ≤ 131072) (P : State Word → Prop)
    (observed : P (runCandidate73 (primitive rest) width s).val)
    {source : List ComputeStmt} (pin : (widthCandidate73 width).surfaceBody = source) :
    StageReadback (SinkPreparation.model rest) source s "candidate_vto_copy_29" width P := by
  unfold StageReadback
  let next := runCandidate73 (primitive rest) width s
  have ran : Trace (SinkPreparation.model rest) bounds (widthCandidate73 width).surfaceBody s next.val :=
    ⟨next.property, safeCandidate73 (primitive rest) width s bounds
      (by decide +kernel) fits (fits.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_29",width)] s next.val :=
    one_write (frameCandidate73 (primitive rest) width s)
  exact ⟨next.val,at_source ran pin,observed,frame⟩

attribute [local irreducible] runCandidate73 Kernels.candidate in
private theorem narrow (rest : Algebra Word) (s : State Word)
    (input : SinkProbability.FirstRows s "candidate_vsoftmax_1" (fun j => fp (VeriTile.Triton.FP.NonAbsorbWideScore.firstProbability j))) :
    StageReadback (SinkPreparation.model rest) ((Kernels.candidate.surfaceBody.drop 407).take 5) s "candidate_vto_copy_29" 131072
      (fun t => FirstHeadRows t "candidate_vto_copy_29" 8 (fun j => bf (weight16 j))) := by
  have words := stageWordsCandidate73 (primitive rest) 131072 s (Nat.le_refl _) input
  exact narrow_at (source := ((Kernels.candidate.surfaceBody.drop 407).take 5)) rest s 131072
    (Nat.le_refl _) (fun t => FirstHeadRows t "candidate_vto_copy_29" 8 (fun j => bf (weight16 j))) words widthCandidate73_exact

def writes : List (RegionName × Nat) := [("candidate_vto_copy_28",8), ("candidate_vcat_5",132096), ("candidate_vsoftmax_1",132096), ("candidate_vto_copy_29",131072)]

theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) bounds
      ((Kernels.candidate.surfaceBody.drop 386).take 26) s t ∧
      (FirstHeadRows t "candidate_vto_copy_29" 8 (fun j => bf (weight16 j))) ∧ Frames writes s t := by
  obtain ⟨a,ran0,cast,fs0⟩ := widen rest s sinks
  have preserved : MemoryAs a "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) :=
    retain_words fs0 (by decide +kernel) scores
  obtain ⟨b,ran1,cat,fs1⟩ := concatenate rest a preserved cast
  obtain ⟨c,ran2,prob,fs2⟩ := softmax rest b cat
  obtain ⟨t,ran3,words,fs3⟩ := narrow rest c prob
  have blocks :
      (((Kernels.candidate.surfaceBody.drop 386).take 5) ++
        (((Kernels.candidate.surfaceBody.drop 391).take 5) ++
          (((Kernels.candidate.surfaceBody.drop 396).take 11) ++
            ((Kernels.candidate.surfaceBody.drop 407).take 5)))) =
      ((Kernels.candidate.surfaceBody.drop 386).take 26) := rfl
  exact ⟨t, at_source (ran0.concat (ran1.concat (ran2.concat ran3))) blocks, words,
    fs0.append (fs1.append (fs2.append fs3))⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkAttention.Second
