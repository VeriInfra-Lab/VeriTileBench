import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailCandidateTotals
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesCandidate38
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.WitnessMath

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.TotalsValues
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord)
open CounterexampleWords (F32 fp32 count counts originalWeight)
open CertifiedStage (Stage kept_cell observed_cell execute scalar_read total_read)
open Tail
open WitnessMath (merged_int repr_count repr_two)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedTactic false

private theorem candidate_totals_from_steps (rest : Algebra Word)
    (s34 s35 s36 s37 s38 s39 s40 s41 : State Word)
    (link35 : s35 = (candidateStage35 rest).finish s34)
    (link36 : s36 = (candidateStage36 rest).finish s35)
    (link37 : s37 = (candidateStage37 rest).finish s36)
    (link38 : s38 = (candidateStage38 rest).finish s37)
    (link39 : s39 = (candidateStage39 rest).finish s38)
    (link40 : s40 = (candidateStage40 rest).finish s39)
    (link41 : s41 = (candidateStage41 rest).finish s40)
    (firstCount : ∀ off : Fin 16, s34.mem "candidate_vsum_2" off.val = Cell.mk .int (count Bool.false off.val : Int))
    (secondCount : ∀ off : Fin 16, s34.mem "candidate_vsum_8" off.val = Cell.mk .int (count Bool.true off.val : Int)) :
    (s41.mem "candidate_vclamp_min_2" 0 = Cell.mk .int 8) ∧
    (∀ off : Fin 16, s41.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int)) ∧
    (s41.mem "candidate_vclamp_min_3" 0 = Cell.mk .int 18) := by
  have value35 : s35.mem "candidate_vsum_9" 0 = Cell.mk .int 16 := by
    apply observed_cell (candidateStage35 rest) s34 s35 link35 "candidate_vsum_9" 0
    simpa only [Tail.candidateStage35, CountSources.group_total] using
      (total_read rest CountSources.candidateGroupSum (by decide +kernel) (by decide +kernel) s34
        (fun j => (count Bool.true j : Int)) (fun j h => secondCount ⟨j,h⟩))
  have value36 : s36.mem "candidate_vfloor_divide_2" 0 = Cell.mk .int 8 := by
    apply observed_cell (candidateStage36 rest) s35 s36 link36 "candidate_vfloor_divide_2" 0
    simpa only [Tail.candidateStage36] using
      (scalar_read rest .half CountSources.candidateGroupHalf (by decide +kernel) (by decide +kernel) s35 16 value35)
  have value37 : s37.mem "candidate_vclamp_min_2" 0 = Cell.mk .int 8 := by
    apply observed_cell (candidateStage37 rest) s36 s37 link37 "candidate_vclamp_min_2" 0
    simpa only [Tail.candidateStage37] using
      (scalar_read rest .clampAtOne CountSources.candidateGroupClamp (by decide +kernel) (by decide +kernel) s36 8 value36)
  have value38 : ∀ off : Fin 16, s38.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int) := by
    intro off
    apply observed_cell (candidateStage38 rest) s37 s38 link38 "candidate_vadd_2" off.val
    have oldCount := (fun (off : Fin 16) => (kept_cell (candidateStage37 rest) s36 s37 link37 "candidate_vsum_2" off.val (by change ("candidate_vsum_2" : RegionName) ≠ "candidate_vclamp_min_2"; decide)).trans ((kept_cell (candidateStage36 rest) s35 s36 link36 "candidate_vsum_2" off.val (by change ("candidate_vsum_2" : RegionName) ≠ "candidate_vfloor_divide_2"; decide)).trans ((kept_cell (candidateStage35 rest) s34 s35 link35 "candidate_vsum_2" off.val (by change ("candidate_vsum_2" : RegionName) ≠ "candidate_vsum_9"; decide)).trans (firstCount off))))
    have newCount := (fun (off : Fin 16) => (kept_cell (candidateStage37 rest) s36 s37 link37 "candidate_vsum_8" off.val (by change ("candidate_vsum_8" : RegionName) ≠ "candidate_vclamp_min_2"; decide)).trans ((kept_cell (candidateStage36 rest) s35 s36 link36 "candidate_vsum_8" off.val (by change ("candidate_vsum_8" : RegionName) ≠ "candidate_vfloor_divide_2"; decide)).trans ((kept_cell (candidateStage35 rest) s34 s35 link35 "candidate_vsum_8" off.val (by change ("candidate_vsum_8" : RegionName) ≠ "candidate_vsum_9"; decide)).trans (secondCount off))))
    have value := BackwardValues.candidate38_value rest s37 off
      (fun q => (count Bool.false q : Int)) (fun q => (count Bool.true q : Int))
      (fun n h => oldCount ⟨n,h⟩) (fun n h => newCount ⟨n,h⟩)
    simpa only [Tail.candidateStage38, CertifiedStage.dense, merged_int] using value
  have value39 : s39.mem "candidate_vsum_10" 0 = Cell.mk .int 36 := by
    apply observed_cell (candidateStage39 rest) s38 s39 link39 "candidate_vsum_10" 0
    simpa only [Tail.candidateStage39, CountSources.combined_total] using
      (total_read rest CountSources.candidateCombinedSum (by decide +kernel) (by decide +kernel) s38
        (fun q => (counts q : Int)) (fun q h => value38 ⟨q,h⟩))
  have value40 : s40.mem "candidate_vfloor_divide_3" 0 = Cell.mk .int 18 := by
    apply observed_cell (candidateStage40 rest) s39 s40 link40 "candidate_vfloor_divide_3" 0
    simpa only [Tail.candidateStage40] using
      (scalar_read rest .half CountSources.candidateCombinedHalf (by decide +kernel) (by decide +kernel) s39 36 value39)
  have value41 : s41.mem "candidate_vclamp_min_3" 0 = Cell.mk .int 18 := by
    apply observed_cell (candidateStage41 rest) s40 s41 link41 "candidate_vclamp_min_3" 0
    simpa only [Tail.candidateStage41] using
      (scalar_read rest .clampAtOne CountSources.candidateCombinedClamp (by decide +kernel) (by decide +kernel) s40 18 (value40))
  exact ⟨((kept_cell (candidateStage41 rest) s40 s41 link41 "candidate_vclamp_min_2" 0 (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vclamp_min_3"; decide)).trans ((kept_cell (candidateStage40 rest) s39 s40 link40 "candidate_vclamp_min_2" 0 (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vfloor_divide_3"; decide)).trans ((kept_cell (candidateStage39 rest) s38 s39 link39 "candidate_vclamp_min_2" 0 (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vsum_10"; decide)).trans ((kept_cell (candidateStage38 rest) s37 s38 link38 "candidate_vclamp_min_2" 0 (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vadd_2"; decide)).trans (value37))))),
    (fun (off : Fin 16) => (kept_cell (candidateStage41 rest) s40 s41 link41 "candidate_vadd_2" off.val (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vclamp_min_3"; decide)).trans ((kept_cell (candidateStage40 rest) s39 s40 link40 "candidate_vadd_2" off.val (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vfloor_divide_3"; decide)).trans ((kept_cell (candidateStage39 rest) s38 s39 link39 "candidate_vadd_2" off.val (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vsum_10"; decide)).trans (value38 off)))),
    (value41)⟩

theorem candidate_totals (rest : Algebra Word) (s34 : State Word)
    (firstCount : ∀ off : Fin 16, s34.mem "candidate_vsum_2" off.val = Cell.mk .int (count Bool.false off.val : Int))
    (secondCount : ∀ off : Fin 16, s34.mem "candidate_vsum_8" off.val = Cell.mk .int (count Bool.true off.val : Int)) :
    ((execute (candidateTotals rest) s34).mem "candidate_vclamp_min_2" 0 = Cell.mk .int 8) ∧
    (∀ off : Fin 16, (execute (candidateTotals rest) s34).mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int)) ∧
    ((execute (candidateTotals rest) s34).mem "candidate_vclamp_min_3" 0 = Cell.mk .int 18) := by
  let s35 := (candidateStage35 rest).finish s34
  let s36 := (candidateStage36 rest).finish s35
  let s37 := (candidateStage37 rest).finish s36
  let s38 := (candidateStage38 rest).finish s37
  let s39 := (candidateStage39 rest).finish s38
  let s40 := (candidateStage40 rest).finish s39
  let s41 := (candidateStage41 rest).finish s40
  have observed := candidate_totals_from_steps rest s34 s35 s36 s37 s38 s39 s40 s41
    rfl rfl rfl rfl rfl rfl rfl firstCount secondCount
  have exactState : execute (candidateTotals rest) s34 = s41 := by
    unfold candidateTotals
    simp only [execute]
    dsimp only [s41, s40, s39, s38, s37, s36, s35]
  let observedAt := fun (final : State Word) => (final.mem "candidate_vclamp_min_2" 0 = Cell.mk .int 8) ∧ (∀ off : Fin 16, final.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int)) ∧ (final.mem "candidate_vclamp_min_3" 0 = Cell.mk .int 18)
  exact Eq.mpr (congrArg observedAt exactState) observed

#axiomsClean candidate_totals

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.TotalsValues
