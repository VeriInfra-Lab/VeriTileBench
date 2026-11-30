import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkConcatenation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWidening
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkLogits

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp canonical_fp32_load witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
  (newCausalHDWord hd_first_row_logits projectionRest)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] SinkConcatenation.runOriginal SinkConcatenation.runCandidateFirst
  SinkConcatenation.runCandidateSecond

private abbrev primitive (rest : Algebra Word) : Algebra Word :=
  witnessRest (SinkPreparation.literalRest rest)

private theorem cast_model_same (rest : Algebra Word) (p : Option ComputeDType)
    (d : FloatDType) (w : Word) : (SinkPreparation.model rest).cast p d d w = w :=
  cast_same _ p d w

def negativeInf16 : FP.Value .bf16 := FP.Value.infinity .bf16 Bool.true

private theorem score_address (g : Fin 8) (j : Fin 129) :
    g.val * 16384 + j.val < 131072 := by
  have hg := g.isLt
  have hj := j.isLt
  omega

private theorem widened_positive : FP.cast .fp32 .ieeeValue positiveInf16 = positiveInfinity := by
  decide +kernel

private theorem widened_negative : FP.cast .fp32 .ieeeValue negativeInf16 = negativeInfinity := by
  decide +kernel

theorem original_concatenation (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    MemoryAs (SinkConcatenation.runOriginal (SinkPreparation.model rest) 264192 s).val
      "vcat_4" 264192 (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16)) := by
  intro i hi
  change (SinkConcatenation.runOriginal (SinkPreparation.model rest) 264192 s).val.mem
    "vcat_4" i = bf (if i % 129 < 128 then positiveInf16 else negativeInf16)
  refine (SinkConcatenation.original_at (SinkPreparation.model rest) 264192 s i hi
    (fun p w => cast_model_same rest p .bf16 w)).trans ?_
  by_cases active : i % 129 < 128
  · rw [if_pos active, if_pos active, scores _ (by omega)]
    rfl
  · rw [if_neg active, if_neg active, sinks _ (by omega)]
    rfl

theorem original_widening (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "vcat_4" 264192
      (fun i => bf (if i % 129 < 128 then positiveInf16 else negativeInf16))) :
    MemoryAs (SinkWidening.runOriginal rest 264192 s).val "vto_copy_22" 264192
      (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity)) := by
  intro i hi
  have narrowed : s.mem "vcat_4" i =
      bf (if i % 129 < 128 then positiveInf16 else negativeInf16) := values i hi
  change (SinkWidening.runOriginal rest 264192 s).val.mem "vto_copy_22" i =
    fp (if i % 129 < 128 then positiveInfinity else negativeInfinity)
  by_cases active : i % 129 < 128
  · rw [if_pos active] at narrowed ⊢
    exact (SinkWidening.original_at rest 264192 s (Nat.le_refl _) i hi positiveInf16 narrowed).trans
      (congrArg fp widened_positive)
  · rw [if_neg active] at narrowed ⊢
    exact (SinkWidening.original_at rest 264192 s (Nat.le_refl _) i hi negativeInf16 narrowed).trans
      (congrArg fp widened_negative)

#axiomsClean original_concatenation
#axiomsClean original_widening

theorem first_sink (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    MemoryAs (SinkWidening.runCandidateFirst rest 8 s).val "candidate_vto_copy_24" 8
      (fun _ => fp negativeInfinity) := by
  intro i hi
  exact (SinkWidening.candidateFirst_at rest 8 s (Nat.le_refl _) i hi negativeInf16
    (values i hi)).trans (congrArg fp widened_negative)

theorem first_concatenation_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_24" 8 (fun _ => fp negativeInfinity)) :
    ∀ (g : Fin 8) (j : Fin 129),
      (SinkConcatenation.runCandidateFirst (SinkPreparation.model rest) rows s).val.mem
        "candidate_vcat_4" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j) := by
  intro g j
  have gFit := g.isLt
  have jFit := j.isLt
  let i := g.val * 16512 + j.val
  have width : i < rows := by unfold i; omega
  have group : i / 16512 % 8 = g.val := by unfold i; omega
  have lane : i % 129 = j.val := by unfold i; omega
  have row : i / 129 % 128 = 0 := by unfold i; omega
  change (SinkConcatenation.runCandidateFirst (SinkPreparation.model rest) rows s).val.mem
    "candidate_vcat_4" i = _
  refine (SinkConcatenation.candidateFirst_at (SinkPreparation.model rest) rows s i width
    (fun p w => cast_model_same rest p .real w)
    (canonical_fp32_load (projectionRest (primitive rest)))).trans ?_
  rw [group, lane, row]
  by_cases active : j.val < 128
  · rw [if_pos active, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt active]
    have atScore := scores _ (score_address g j)
    have word := hd_first_row_logits g (⟨j.val,active⟩ : Fin 128)
    change newCausalHDWord (g.val * 16384 + j.val) = _ at word
    rw [atScore]
    change fp (newCausalHDWord (g.val * 16384 + j.val)) = _
    rw [word]
    rfl
  · rw [if_neg active, sinks _ gFit]
    have nonzero : j.val ≠ 0 := by omega
    rw [SinkSoftmax.candidateLogit, if_neg nonzero]
    rfl

theorem first_concatenation (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_24" 8 (fun _ => fp negativeInfinity)) :
    ∀ (g : Fin 8) (j : Fin 129),
      (SinkConcatenation.runCandidateFirst (SinkPreparation.model rest) 132096 s).val.mem
        "candidate_vcat_4" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j) :=
  first_concatenation_at rest 132096 s (Nat.le_refl _) scores sinks

#axiomsClean first_concatenation_at
#axiomsClean first_sink
#axiomsClean first_concatenation

theorem second_sink (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    MemoryAs (SinkWidening.runCandidateSecond rest 8 s).val "candidate_vto_copy_28" 8
      (fun _ => fp negativeInfinity) := by
  intro i hi
  exact (SinkWidening.candidateSecond_at rest 8 s (Nat.le_refl _) i hi negativeInf16
    (values i hi)).trans (congrArg fp widened_negative)

theorem second_concatenation_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity)) :
    ∀ (g : Fin 8) (j : Fin 129),
      (SinkConcatenation.runCandidateSecond (SinkPreparation.model rest) rows s).val.mem
        "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j) := by
  intro g j
  have gFit := g.isLt
  have jFit := j.isLt
  let i := g.val * 16512 + j.val
  have width : i < rows := by unfold i; omega
  have group : i / 16512 % 8 = g.val := by unfold i; omega
  have lane : i % 129 = j.val := by unfold i; omega
  have row : i / 129 % 128 = 0 := by unfold i; omega
  change (SinkConcatenation.runCandidateSecond (SinkPreparation.model rest) rows s).val.mem
    "candidate_vcat_5" i = _
  refine (SinkConcatenation.candidateSecond_at (SinkPreparation.model rest) rows s i width
    (fun p w => cast_model_same rest p .real w)
    (canonical_fp32_load (projectionRest (primitive rest)))).trans ?_
  rw [group, lane, row]
  by_cases active : j.val < 128
  · rw [if_pos active, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt active]
    have atScore := scores _ (score_address g j)
    have word := hd_first_row_logits g (⟨j.val,active⟩ : Fin 128)
    change newCausalHDWord (g.val * 16384 + j.val) = _ at word
    rw [atScore]
    change fp (newCausalHDWord (g.val * 16384 + j.val)) = _
    rw [word]
    rfl
  · rw [if_neg active, sinks _ gFit]
    have nonzero : j.val ≠ 0 := by omega
    rw [SinkSoftmax.candidateLogit, if_neg nonzero]
    rfl

theorem second_concatenation (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sinks : MemoryAs s "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity)) :
    ∀ (g : Fin 8) (j : Fin 129),
      (SinkConcatenation.runCandidateSecond (SinkPreparation.model rest) 132096 s).val.mem
        "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j) :=
  second_concatenation_at rest 132096 s (Nat.le_refl _) scores sinks

#axiomsClean second_concatenation_at
#axiomsClean second_sink
#axiomsClean second_concatenation

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkLogits
