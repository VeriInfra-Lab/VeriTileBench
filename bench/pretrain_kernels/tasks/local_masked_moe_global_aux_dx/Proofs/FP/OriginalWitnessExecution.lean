import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutedCounts
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.OriginalTotalsValues
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.OriginalCoefficients
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.OriginalGradientValues

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.WitnessExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CounterexampleInputs (bounds model sample)
open CounterexampleWords (active sigmoid gradient)
open WitnessMath (groupRow observedExpert outputLane observed_index witness_word)
open CertifiedStage (Stage preserves)
open Tail

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2500

private theorem flatten_parts {α : Type} (stages : List (List α)) (a b c d : Nat)
    (last : (stages.drop (a + b + c)).length ≤ d) :
    stages.flatten = (stages.take a).flatten ++ (((stages.drop a).take b).flatten ++
      (((stages.drop (a + b)).take c).flatten ++ ((stages.drop (a + b + c)).take d).flatten)) := by
  have split (stages : List (List α)) (n : Nat) :
      stages.flatten = (stages.take n).flatten ++ (stages.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  calc
    stages.flatten = _ := split stages a
    _ = (stages.take a).flatten ++ (((stages.drop a).take b).flatten ++ (stages.drop (a + b)).flatten) :=
      congrArg _ (by simpa only [List.drop_drop] using split (stages.drop a) b)
    _ = _ := by
      rw [split (stages.drop (a + b)) c, List.drop_drop, List.take_of_length_le last]

theorem original_source (rest : Algebra Word) :
    Kernels.original.surfaceBody =
      RoutedCounts.code (RoutedCounts.original rest) ++
        (CertifiedStage.code (originalTotals rest) ++
          (CertifiedStage.code (originalCoefficient rest) ++
            CertifiedStage.code (originalGradient rest))) := by
  have parts := flatten_parts StageSources.originalStages 35 11
    11 10 (by decide +kernel)
  exact StageSources.original_source.symm.trans (parts.trans
    (congrArg₂ List.append (RoutedCounts.original_source rest)
      (congrArg₂ List.append (originalTotals_source rest)
        (congrArg₂ List.append (originalCoefficient_source rest) (originalGradient_source rest)))))

#axiomsClean original_source

theorem original_trace (rest : Algebra Word) :
    ∃ t, Trace (model rest) bounds Kernels.original.surfaceBody sample t ∧
      t.mem "out" outputLane.val = Cell.mk .bf16 (store16 (gradient Bool.false)) := by
  obtain ⟨routed, routeRun, _, cells⟩ :=
    RoutedCounts.execute rest (RoutedCounts.original rest) (RoutedCounts.original_fits rest)
  let totals := CertifiedStage.execute (originalTotals rest) routed
  let weighted := CertifiedStage.execute (originalCoefficient rest) totals
  let done := CertifiedStage.execute (originalGradient rest) weighted
  have totalRead := TotalsValues.original_totals rest routed cells.first cells.second
  have gateAt (i : Fin 32) : totals.mem "vbitwise_not_1" i.val = Cell.mk .bool (active Bool.true i.val) := by
    have intact := preserves (originalTotals rest) routed "vbitwise_not_1" i.val
      (by change ("vbitwise_not_1" : RegionName) ∉ (["vsum_9", "vfloor_divide_2", "vadd_2", "vsum_10", "vfloor_divide_3", "vmul_9", "vclamp_min_2", "vdiv_4", "vdiv_5", "vmul_10", "vclamp_min_3"] : List RegionName); decide +kernel)
    exact intact.trans (cells.enabled i)
  have coeff := CoefficientValues.original_coefficients rest totals totalRead.1 totalRead.1 totalRead.2 gateAt
  have rowSigmoid (e : Fin 16) :
      weighted.mem "vsigmoid_1" (groupRow * 16 + e.val) =
        Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
    let off := groupRow * 16 + e.val
    have laneFit := e.isLt
    have inside : off < 512 := by unfold off groupRow; omega
    have row : off / 16 = groupRow := by dsimp [off]; omega
    have col : off % 16 = e.val := by dsimp [off]; omega
    have unchangedTotals := preserves (originalTotals rest) routed "vsigmoid_1" off
      (by change ("vsigmoid_1" : RegionName) ∉ (["vsum_9", "vfloor_divide_2", "vadd_2", "vsum_10", "vfloor_divide_3", "vmul_9", "vclamp_min_2", "vdiv_4", "vdiv_5", "vmul_10", "vclamp_min_3"] : List RegionName); decide +kernel)
    have unchangedWeight := preserves (originalCoefficient rest) totals "vsigmoid_1" off
      (by change ("vsigmoid_1" : RegionName) ∉ (["vsum_11", "vmul_11", "vsum_12", "vmul_12", "vmul_13", "vreciprocal_1", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18"] : List RegionName); decide +kernel)
    have observed := cells.sigmoid off inside
    change routed.mem _ off = Cell.mk .real (store32 (sigmoid (off / 16) (off % 16))) at observed
    rw [row, col] at observed
    exact unchangedWeight.trans (unchangedTotals.trans observed)
  have rowDenominator :
      weighted.mem "vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
    have unchangedTotals := preserves (originalTotals rest) routed "vadd_1" groupRow
      (by change ("vadd_1" : RegionName) ∉ (["vsum_9", "vfloor_divide_2", "vadd_2", "vsum_10", "vfloor_divide_3", "vmul_9", "vclamp_min_2", "vdiv_4", "vdiv_5", "vmul_10", "vclamp_min_3"] : List RegionName); decide +kernel)
    have unchangedWeight := preserves (originalCoefficient rest) totals "vadd_1" groupRow
      (by change ("vadd_1" : RegionName) ∉ (["vsum_11", "vmul_11", "vsum_12", "vmul_12", "vmul_13", "vreciprocal_1", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18"] : List RegionName); decide +kernel)
    exact unchangedWeight.trans (unchangedTotals.trans (cells.denominator groupRow (by decide)))
  have observation := GradientValues.original_gradient rest weighted rowSigmoid rowDenominator coeff observedExpert
  have pieces : Trace (model rest) bounds
      (RoutedCounts.code (RoutedCounts.original rest) ++
        (CertifiedStage.code (originalTotals rest) ++
          (CertifiedStage.code (originalCoefficient rest) ++ CertifiedStage.code (originalGradient rest)))) sample done :=
    routeRun.concat ((CertifiedStage.traced (originalTotals rest) routed).concat
      ((CertifiedStage.traced (originalCoefficient rest) totals).concat
        (CertifiedStage.traced (originalGradient rest) weighted)))
  have actual : Trace (model rest) bounds Kernels.original.surfaceBody sample done :=
    (original_source rest).symm ▸ pieces
  refine ⟨done, actual, ?_⟩
  rw [observed_index, ← witness_word]
  exact observation

#axiomsClean original_trace

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.WitnessExecution
