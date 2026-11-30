import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkProbability

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkScratchWords

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability (FirstRows)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp firstProbability wideFirstRow)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

private abbrev probabilityRest (rest : Algebra Word) : Algebra Word :=
  projectionRest (SinkPreparation.literalRest rest)

theorem first_row_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_4" (g.val * 16512 + j.val) = fp (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j)) :
    FirstRows (SinkSoftmaxStages.runCandidateFirst rest rows s).val "candidate_vsoftmax"
      (fun j => fp (firstProbability j)) := by
  intro g j
  have gFit := g.isLt
  have jFit := j.isLt
  let off : Fin rows := ⟨g.val * 16512 + j.val, by omega⟩
  have loc (k : Fin 129) :
      SinkSoftmaxStages.candidateFirstAddress off.val k.val = g.val * 16512 + k.val := by
    unfold SinkSoftmaxStages.candidateFirstAddress
    change ((g.val * 16512 + j.val) / 16512 % 8) * 16512 +
      ((g.val * 16512 + j.val) / 129 % 128) * 129 + k.val % 129 =
      g.val * 16512 + k.val
    have kFit := k.isLt
    omega
  have read (k : Fin 129) :
      SinkSoftmaxStages.candidateFirstRow rows s (off,k,PUnit.unit) =
        store32 (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits k) := by
    unfold SinkSoftmaxStages.candidateFirstRow
    rw [loc k, logits g k]
    rfl
  have offLane : off.val % 129 = j.val := by
    change (g.val * 16512 + j.val) % 129 = j.val
    omega
  have chosen : (s.mem "candidate_vcat_4"
      (SinkSoftmaxStages.candidateFirstAddress off.val (off.val % 129))).read .real =
      store32 (wideFirstRow j) := by
    have selected := read j.castSucc
    rw [offLane]
    change (s.mem "candidate_vcat_4" (SinkSoftmaxStages.candidateFirstAddress off.val j.val)).read .real =
      store32 (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j.castSucc)
    exact selected
  change (SinkSoftmaxStages.runCandidateFirst rest rows s).val.mem "candidate_vsoftmax" off.val = _
  have observed := SinkSoftmaxStages.candidateFirst_at rest rows s off
  have result := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.first_row (probabilityRest rest) _ off j read
  exact observed.trans (congrArg (Cell.mk .real)
    ((congrArg (SinkSoftmax.rowValue _ (SinkSoftmaxStages.candidateFirstRow rows s) off) chosen).trans result))

theorem first_row (rest : Algebra Word) (s : State Word)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_4" (g.val * 16512 + j.val) = fp (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j)) :
    FirstRows (SinkSoftmaxStages.runCandidateFirst rest 132096 s).val "candidate_vsoftmax"
      (fun j => fp (firstProbability j)) :=
  first_row_at rest 132096 s (Nat.le_refl _) logits

#axiomsClean first_row_at
#axiomsClean first_row

theorem second_row_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j)) :
    FirstRows (SinkSoftmaxStages.runCandidateSecond rest rows s).val "candidate_vsoftmax_1"
      (fun j => fp (firstProbability j)) := by
  intro g j
  have gFit := g.isLt
  have jFit := j.isLt
  let off : Fin rows := ⟨g.val * 16512 + j.val, by omega⟩
  have loc (k : Fin 129) :
      SinkSoftmaxStages.candidateSecondAddress off.val k.val = g.val * 16512 + k.val := by
    unfold SinkSoftmaxStages.candidateSecondAddress
    change ((g.val * 16512 + j.val) / 16512 % 8) * 16512 +
      ((g.val * 16512 + j.val) / 129 % 128) * 129 + k.val % 129 =
      g.val * 16512 + k.val
    have kFit := k.isLt
    omega
  have read (k : Fin 129) :
      SinkSoftmaxStages.candidateSecondRow rows s (off,k,PUnit.unit) =
        store32 (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits k) := by
    unfold SinkSoftmaxStages.candidateSecondRow
    rw [loc k, logits g k]
    rfl
  have offLane : off.val % 129 = j.val := by
    change (g.val * 16512 + j.val) % 129 = j.val
    omega
  have chosen : (s.mem "candidate_vcat_5"
      (SinkSoftmaxStages.candidateSecondAddress off.val (off.val % 129))).read .real =
      store32 (wideFirstRow j) := by
    have selected := read j.castSucc
    rw [offLane]
    change (s.mem "candidate_vcat_5" (SinkSoftmaxStages.candidateSecondAddress off.val j.val)).read .real =
      store32 (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j.castSucc)
    exact selected
  change (SinkSoftmaxStages.runCandidateSecond rest rows s).val.mem "candidate_vsoftmax_1" off.val = _
  have observed := SinkSoftmaxStages.candidateSecond_at rest rows s off
  have result := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.first_row (probabilityRest rest) _ off j read
  exact observed.trans (congrArg (Cell.mk .real)
    ((congrArg (SinkSoftmax.rowValue _ (SinkSoftmaxStages.candidateSecondRow rows s) off) chosen).trans result))

theorem second_row (rest : Algebra Word) (s : State Word)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability.logits j)) :
    FirstRows (SinkSoftmaxStages.runCandidateSecond rest 132096 s).val "candidate_vsoftmax_1"
      (fun j => fp (firstProbability j)) :=
  second_row_at rest 132096 s (Nat.le_refl _) logits

#axiomsClean second_row_at
#axiomsClean second_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkScratchWords
