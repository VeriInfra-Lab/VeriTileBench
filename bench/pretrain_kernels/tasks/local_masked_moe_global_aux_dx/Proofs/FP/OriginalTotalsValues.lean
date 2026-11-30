import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailOriginalTotals
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesOriginal37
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

private theorem original_totals_from_steps (rest : Algebra Word)
    (s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 : State Word)
    (link35 : s35 = (originalStage35 rest).finish s34)
    (link36 : s36 = (originalStage36 rest).finish s35)
    (link37 : s37 = (originalStage37 rest).finish s36)
    (link38 : s38 = (originalStage38 rest).finish s37)
    (link39 : s39 = (originalStage39 rest).finish s38)
    (link40 : s40 = (originalStage40 rest).finish s39)
    (link41 : s41 = (originalStage41 rest).finish s40)
    (link42 : s42 = (originalStage42 rest).finish s41)
    (link43 : s43 = (originalStage43 rest).finish s42)
    (link44 : s44 = (originalStage44 rest).finish s43)
    (link45 : s45 = (originalStage45 rest).finish s44)
    (firstCount : ∀ off : Fin 16, s34.mem "vsum_2" off.val = Cell.mk .int (count Bool.false off.val : Int))
    (secondCount : ∀ off : Fin 16, s34.mem "vsum_8" off.val = Cell.mk .int (count Bool.true off.val : Int)) :
    (s45.mem "vclamp_min_3" 0 = Cell.mk .int 8) ∧
    (∀ off : Fin 16, s45.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val))) := by
  have value35 : s35.mem "vsum_9" 0 = Cell.mk .int 16 := by
    apply observed_cell (originalStage35 rest) s34 s35 link35 "vsum_9" 0
    simpa only [Tail.originalStage35, CountSources.group_total] using
      (total_read rest CountSources.originalGroupSum (by decide +kernel) (by decide +kernel) s34
        (fun j => (count Bool.true j : Int)) (fun j h => secondCount ⟨j,h⟩))
  have value36 : s36.mem "vfloor_divide_2" 0 = Cell.mk .int 8 := by
    apply observed_cell (originalStage36 rest) s35 s36 link36 "vfloor_divide_2" 0
    simpa only [Tail.originalStage36] using
      (scalar_read rest .half CountSources.originalGroupHalf (by decide +kernel) (by decide +kernel) s35 16 value35)
  have value37 : ∀ off : Fin 16, s37.mem "vadd_2" off.val = Cell.mk .int (counts off.val : Int) := by
    intro off
    apply observed_cell (originalStage37 rest) s36 s37 link37 "vadd_2" off.val
    have oldCount := (fun (off : Fin 16) => (kept_cell (originalStage36 rest) s35 s36 link36 "vsum_2" off.val (by change ("vsum_2" : RegionName) ≠ "vfloor_divide_2"; decide)).trans ((kept_cell (originalStage35 rest) s34 s35 link35 "vsum_2" off.val (by change ("vsum_2" : RegionName) ≠ "vsum_9"; decide)).trans (firstCount off)))
    have newCount := (fun (off : Fin 16) => (kept_cell (originalStage36 rest) s35 s36 link36 "vsum_8" off.val (by change ("vsum_8" : RegionName) ≠ "vfloor_divide_2"; decide)).trans ((kept_cell (originalStage35 rest) s34 s35 link35 "vsum_8" off.val (by change ("vsum_8" : RegionName) ≠ "vsum_9"; decide)).trans (secondCount off)))
    have value := BackwardValues.original37_value rest s36 off
      (fun q => (count Bool.false q : Int)) (fun q => (count Bool.true q : Int))
      (fun n h => oldCount ⟨n,h⟩) (fun n h => newCount ⟨n,h⟩)
    simpa only [Tail.originalStage37, CertifiedStage.dense, merged_int] using value
  have value38 : s38.mem "vsum_10" 0 = Cell.mk .int 36 := by
    apply observed_cell (originalStage38 rest) s37 s38 link38 "vsum_10" 0
    simpa only [Tail.originalStage38, CountSources.combined_total] using
      (total_read rest CountSources.originalCombinedSum (by decide +kernel) (by decide +kernel) s37
        (fun q => (counts q : Int)) (fun q h => value37 ⟨q,h⟩))
  have value39 : s39.mem "vfloor_divide_3" 0 = Cell.mk .int 18 := by
    apply observed_cell (originalStage39 rest) s38 s39 link39 "vfloor_divide_3" 0
    simpa only [Tail.originalStage39] using
      (scalar_read rest .half CountSources.originalCombinedHalf (by decide +kernel) (by decide +kernel) s38 36 value38)
  have value40 : s40.mem "vmul_9" 0 = Cell.mk .int 16 := by
    apply observed_cell (originalStage40 rest) s39 s40 link40 "vmul_9" 0
    have groupSize := ((kept_cell (originalStage39 rest) s38 s39 link39 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vfloor_divide_3"; decide)).trans ((kept_cell (originalStage38 rest) s37 s38 link38 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vsum_10"; decide)).trans ((kept_cell (originalStage37 rest) s36 s37 link37 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vadd_2"; decide)).trans (value36))))
    have value := BackwardValues.original40_value rest s39 0 (fun _ => 8)
      (fun q h => by
        have zero : q = 0 := by omega
        simpa only [zero] using groupSize)
    simpa only [Tail.originalStage40, CertifiedStage.dense] using value
  have value41 : s41.mem "vclamp_min_2" 0 = Cell.mk .int 18 := by
    apply observed_cell (originalStage41 rest) s40 s41 link41 "vclamp_min_2" 0
    simpa only [Tail.originalStage41] using
      (scalar_read rest .clampAtOne CountSources.originalCombinedClamp (by decide +kernel) (by decide +kernel) s40 18 ((kept_cell (originalStage40 rest) s39 s40 link40 "vfloor_divide_3" 0 (by change ("vfloor_divide_3" : RegionName) ≠ "vmul_9"; decide)).trans (value39)))
  have value42 : s42.mem "vdiv_4" 0 = Cell.mk .real (store32 (fp32 (8 / 9))) := by
    apply observed_cell (originalStage42 rest) s41 s42 link42 "vdiv_4" 0
    exact Ratio.readback rest s41 ((kept_cell (originalStage41 rest) s40 s41 link41 "vmul_9" 0 (by change ("vmul_9" : RegionName) ≠ "vclamp_min_2"; decide)).trans (value40)) value41
  have value43 : ∀ off : Fin 16, s43.mem "vdiv_5" off.val = Cell.mk .real (store32 (FP.div .ieeeValue (fp32 (counts off.val)) (fp32 2))) := by
    intro off
    apply observed_cell (originalStage43 rest) s42 s43 link43 "vdiv_5" off.val
    have previous := (fun (off : Fin 16) => (kept_cell (originalStage42 rest) s41 s42 link42 "vadd_2" off.val (by change ("vadd_2" : RegionName) ≠ "vdiv_4"; decide)).trans ((kept_cell (originalStage41 rest) s40 s41 link41 "vadd_2" off.val (by change ("vadd_2" : RegionName) ≠ "vclamp_min_2"; decide)).trans ((kept_cell (originalStage40 rest) s39 s40 link40 "vadd_2" off.val (by change ("vadd_2" : RegionName) ≠ "vmul_9"; decide)).trans ((kept_cell (originalStage39 rest) s38 s39 link39 "vadd_2" off.val (by change ("vadd_2" : RegionName) ≠ "vfloor_divide_3"; decide)).trans ((kept_cell (originalStage38 rest) s37 s38 link38 "vadd_2" off.val (by change ("vadd_2" : RegionName) ≠ "vsum_10"; decide)).trans (value37 off))))))
    have value := BackwardValues.original43_value rest s42 off (fun i => (counts i : Int))
      (fun i h => previous ⟨i,h⟩)
    simpa only [Tail.originalStage43, CertifiedStage.dense, repr_count off, repr_two] using value
  have value44 : ∀ off : Fin 16, s44.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val)) := by
    intro off
    apply observed_cell (originalStage44 rest) s43 s44 link44 "vmul_10" off.val
    have explicitRatio := ((kept_cell (originalStage43 rest) s42 s43 link43 "vdiv_4" 0 (by change ("vdiv_4" : RegionName) ≠ "vdiv_5"; decide)).trans (value42))
    have value := BackwardValues.original44_value rest s43 off
      (fun i => FP.div .ieeeValue (fp32 (counts i)) (fp32 2)) (fun _ => fp32 (8 / 9))
      (fun i h => value43 ⟨i,h⟩)
      (fun i h => by
        have zero : i = 0 := by omega
        simpa only [zero] using explicitRatio)
    simpa only [Tail.originalStage44, CertifiedStage.dense, originalWeight] using value
  have value45 : s45.mem "vclamp_min_3" 0 = Cell.mk .int 8 := by
    apply observed_cell (originalStage45 rest) s44 s45 link45 "vclamp_min_3" 0
    simpa only [Tail.originalStage45] using
      (scalar_read rest .clampAtOne CountSources.originalGroupClamp (by decide +kernel) (by decide +kernel) s44 8 ((kept_cell (originalStage44 rest) s43 s44 link44 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vmul_10"; decide)).trans ((kept_cell (originalStage43 rest) s42 s43 link43 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vdiv_5"; decide)).trans ((kept_cell (originalStage42 rest) s41 s42 link42 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vdiv_4"; decide)).trans ((kept_cell (originalStage41 rest) s40 s41 link41 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vclamp_min_2"; decide)).trans ((kept_cell (originalStage40 rest) s39 s40 link40 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vmul_9"; decide)).trans ((kept_cell (originalStage39 rest) s38 s39 link39 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vfloor_divide_3"; decide)).trans ((kept_cell (originalStage38 rest) s37 s38 link38 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vsum_10"; decide)).trans ((kept_cell (originalStage37 rest) s36 s37 link37 "vfloor_divide_2" 0 (by change ("vfloor_divide_2" : RegionName) ≠ "vadd_2"; decide)).trans (value36))))))))))
  exact ⟨(value45),
    (fun (off : Fin 16) => (kept_cell (originalStage45 rest) s44 s45 link45 "vmul_10" off.val (by change ("vmul_10" : RegionName) ≠ "vclamp_min_3"; decide)).trans (value44 off))⟩

theorem original_totals (rest : Algebra Word) (s34 : State Word)
    (firstCount : ∀ off : Fin 16, s34.mem "vsum_2" off.val = Cell.mk .int (count Bool.false off.val : Int))
    (secondCount : ∀ off : Fin 16, s34.mem "vsum_8" off.val = Cell.mk .int (count Bool.true off.val : Int)) :
    ((execute (originalTotals rest) s34).mem "vclamp_min_3" 0 = Cell.mk .int 8) ∧
    (∀ off : Fin 16, (execute (originalTotals rest) s34).mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val))) := by
  let s35 := (originalStage35 rest).finish s34
  let s36 := (originalStage36 rest).finish s35
  let s37 := (originalStage37 rest).finish s36
  let s38 := (originalStage38 rest).finish s37
  let s39 := (originalStage39 rest).finish s38
  let s40 := (originalStage40 rest).finish s39
  let s41 := (originalStage41 rest).finish s40
  let s42 := (originalStage42 rest).finish s41
  let s43 := (originalStage43 rest).finish s42
  let s44 := (originalStage44 rest).finish s43
  let s45 := (originalStage45 rest).finish s44
  have observed := original_totals_from_steps rest s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl firstCount secondCount
  have exactState : execute (originalTotals rest) s34 = s45 := by
    unfold originalTotals
    simp only [execute]
    dsimp only [s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35]
  let observedAt := fun (final : State Word) => (final.mem "vclamp_min_3" 0 = Cell.mk .int 8) ∧ (∀ off : Fin 16, final.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val)))
  exact Eq.mpr (congrArg observedAt exactState) observed

#axiomsClean original_totals

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.TotalsValues
