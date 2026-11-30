import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmaxStages
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp firstProbability witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore projectionRest wideHDFirstRow)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
attribute [local irreducible] SinkSoftmaxStages.runCandidateFirst SinkSoftmaxStages.runCandidateSecond

private abbrev probabilityRest (rest : Algebra Word) : Algebra Word :=
  projectionRest (SinkPreparation.literalRest rest)

theorem original_cell_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (logits : MemoryAs s "vto_copy_22" 264192
      (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity)))
    (off : Fin rows) :
    (SinkSoftmaxStages.runOriginal rest rows s).val.mem "vsoftmax" off.val = fp nan32 := by
  have address (lane : Fin 129) :
      SinkSoftmaxStages.originalAddress off.val lane.val < 264192 := by
    unfold SinkSoftmaxStages.originalAddress
    have hi := off.isLt
    have hj := lane.isLt
    omega
  have column (lane : Fin 129) :
      SinkSoftmaxStages.originalAddress off.val lane.val % 129 = lane.val := by
    unfold SinkSoftmaxStages.originalAddress
    have hj := lane.isLt
    omega
  have read (lane : Fin 129) :
      SinkSoftmaxStages.originalRow rows s (off,lane,PUnit.unit) =
        store32 (SinkSoftmax.originalLogit lane) := by
    unfold SinkSoftmaxStages.originalRow
    rw [logits _ (address lane)]
    simp only [column lane] <;> rfl
  let j : Fin 129 := ⟨off.val % 129, Nat.mod_lt _ (by decide)⟩
  have chosen : (s.mem "vto_copy_22"
      (SinkSoftmaxStages.originalAddress off.val (off.val % 129))).read .real =
      store32 (SinkSoftmax.originalLogit j) := read j
  have observed := SinkSoftmaxStages.original_at rest rows s off
  have result := SinkSoftmax.original_probability_all (probabilityRest rest) _ off j read
  exact observed.trans (congrArg (Cell.mk .real)
    ((congrArg (SinkSoftmax.rowValue _ (SinkSoftmaxStages.originalRow rows s) off) chosen).trans result))

theorem original_memory (rest : Algebra Word) (rows : Nat) (s : State Word)
    (logits : MemoryAs s "vto_copy_22" 264192
      (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity))) :
    MemoryAs (SinkSoftmaxStages.runOriginal rest rows s).val "vsoftmax" rows (fun _ => fp nan32) :=
  fun i inside => original_cell_at rest rows s logits ⟨i,inside⟩

theorem original_cell (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "vto_copy_22" 264192
      (fun i => fp (if i % 129 < 128 then positiveInfinity else negativeInfinity)))
    (off : Fin 264192) :
    (SinkSoftmaxStages.runOriginal rest 264192 s).val.mem "vsoftmax" off.val = fp nan32 :=
  original_cell_at rest 264192 s logits off

/-- Only the first query row of each head is needed for the counterexample. -/
def FirstRows (s : State Word) (r : RegionName) (word : Fin 128 → Cell Word) : Prop :=
  ∀ (g : Fin 8) (j : Fin 128), s.mem r (g.val * 16512 + j.val) = word j

theorem first_row_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_4" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :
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
        store32 (SinkSoftmax.candidateLogit k) := by
    unfold SinkSoftmaxStages.candidateFirstRow
    rw [loc k, logits g k]
    rfl
  have offLane : off.val % 129 = j.val := by
    change (g.val * 16512 + j.val) % 129 = j.val
    omega
  have chosen : (s.mem "candidate_vcat_4"
      (SinkSoftmaxStages.candidateFirstAddress off.val (off.val % 129))).read .real =
      store32 (wideHDFirstRow j) := by
    have selected := read j.castSucc
    rw [offLane]
    change (s.mem "candidate_vcat_4" (SinkSoftmaxStages.candidateFirstAddress off.val j.val)).read .real =
      store32 (SinkSoftmax.candidateLogit j.castSucc)
    exact selected
  change (SinkSoftmaxStages.runCandidateFirst rest rows s).val.mem "candidate_vsoftmax" off.val = _
  have observed := SinkSoftmaxStages.candidateFirst_at rest rows s off
  have result := SinkSoftmax.candidate_probability (probabilityRest rest) _ off j read
  exact observed.trans (congrArg (Cell.mk .real)
    ((congrArg (SinkSoftmax.rowValue _ (SinkSoftmaxStages.candidateFirstRow rows s) off) chosen).trans result))

theorem first_row (rest : Algebra Word) (s : State Word)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_4" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :
    FirstRows (SinkSoftmaxStages.runCandidateFirst rest 132096 s).val "candidate_vsoftmax"
      (fun j => fp (firstProbability j)) :=
  first_row_at rest 132096 s (Nat.le_refl _) logits

#axiomsClean first_row_at
#axiomsClean first_row

theorem second_row_at (rest : Algebra Word) (rows : Nat) (s : State Word)
    (complete : 132096 ≤ rows)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :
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
        store32 (SinkSoftmax.candidateLogit k) := by
    unfold SinkSoftmaxStages.candidateSecondRow
    rw [loc k, logits g k]
    rfl
  have offLane : off.val % 129 = j.val := by
    change (g.val * 16512 + j.val) % 129 = j.val
    omega
  have chosen : (s.mem "candidate_vcat_5"
      (SinkSoftmaxStages.candidateSecondAddress off.val (off.val % 129))).read .real =
      store32 (wideHDFirstRow j) := by
    have selected := read j.castSucc
    rw [offLane]
    change (s.mem "candidate_vcat_5" (SinkSoftmaxStages.candidateSecondAddress off.val j.val)).read .real =
      store32 (SinkSoftmax.candidateLogit j.castSucc)
    exact selected
  change (SinkSoftmaxStages.runCandidateSecond rest rows s).val.mem "candidate_vsoftmax_1" off.val = _
  have observed := SinkSoftmaxStages.candidateSecond_at rest rows s off
  have result := SinkSoftmax.candidate_probability (probabilityRest rest) _ off j read
  exact observed.trans (congrArg (Cell.mk .real)
    ((congrArg (SinkSoftmax.rowValue _ (SinkSoftmaxStages.candidateSecondRow rows s) off) chosen).trans result))

theorem second_row (rest : Algebra Word) (s : State Word)
    (logits : ∀ (g : Fin 8) (j : Fin 129),
      s.mem "candidate_vcat_5" (g.val * 16512 + j.val) = fp (SinkSoftmax.candidateLogit j)) :
    FirstRows (SinkSoftmaxStages.runCandidateSecond rest 132096 s).val "candidate_vsoftmax_1"
      (fun j => fp (firstProbability j)) :=
  second_row_at rest 132096 s (Nat.le_refl _) logits

#axiomsClean second_row_at
#axiomsClean second_row

#axiomsClean original_cell_at
#axiomsClean original_memory
#axiomsClean original_cell

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability
