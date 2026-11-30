import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutedCounts
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CandidateTotalsValues
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CandidateCoefficients
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CandidateGradientValues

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

theorem candidate_source (rest : Algebra Word) :
    Kernels.candidate.surfaceBody =
      RoutedCounts.code (RoutedCounts.candidate rest) ++
        (CertifiedStage.code (candidateTotals rest) ++
          (CertifiedStage.code (candidateCoefficient rest) ++
            CertifiedStage.code (candidateGradient rest))) := by
  have parts := flatten_parts StageSources.candidateStages 35 7
    11 10 (by decide +kernel)
  exact StageSources.candidate_source.symm.trans (parts.trans
    (congrArg₂ List.append (RoutedCounts.candidate_source rest)
      (congrArg₂ List.append (candidateTotals_source rest)
        (congrArg₂ List.append (candidateCoefficient_source rest) (candidateGradient_source rest)))))

#axiomsClean candidate_source

theorem candidate_trace (rest : Algebra Word) :
    ∃ t, Trace (model rest) bounds Kernels.candidate.surfaceBody sample t ∧
      t.mem "out" outputLane.val = Cell.mk .bf16 (store16 (gradient Bool.true)) := by
  obtain ⟨routed, routeRun, _, cells⟩ :=
    RoutedCounts.execute rest (RoutedCounts.candidate rest) (RoutedCounts.candidate_fits rest)
  let totals := CertifiedStage.execute (candidateTotals rest) routed
  let weighted := CertifiedStage.execute (candidateCoefficient rest) totals
  let done := CertifiedStage.execute (candidateGradient rest) weighted
  have totalRead := TotalsValues.candidate_totals rest routed cells.first cells.second
  have gateAt (i : Fin 32) : totals.mem "candidate_vbitwise_not_1" i.val = Cell.mk .bool (active Bool.true i.val) := by
    have intact := preserves (candidateTotals rest) routed "candidate_vbitwise_not_1" i.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ∉ (["candidate_vsum_9", "candidate_vfloor_divide_2", "candidate_vclamp_min_2", "candidate_vadd_2", "candidate_vsum_10", "candidate_vfloor_divide_3", "candidate_vclamp_min_3"] : List RegionName); decide +kernel)
    exact intact.trans (cells.enabled i)
  have coeff := CoefficientValues.candidate_coefficients rest totals totalRead.1 totalRead.2.2 totalRead.2.1 gateAt
  have rowSigmoid (e : Fin 16) :
      weighted.mem "candidate_vsigmoid_1" (groupRow * 16 + e.val) =
        Cell.mk .real (store32 (sigmoid groupRow e.val)) := by
    let off := groupRow * 16 + e.val
    have laneFit := e.isLt
    have inside : off < 512 := by unfold off groupRow; omega
    have row : off / 16 = groupRow := by dsimp [off]; omega
    have col : off % 16 = e.val := by dsimp [off]; omega
    have unchangedTotals := preserves (candidateTotals rest) routed "candidate_vsigmoid_1" off
      (by change ("candidate_vsigmoid_1" : RegionName) ∉ (["candidate_vsum_9", "candidate_vfloor_divide_2", "candidate_vclamp_min_2", "candidate_vadd_2", "candidate_vsum_10", "candidate_vfloor_divide_3", "candidate_vclamp_min_3"] : List RegionName); decide +kernel)
    have unchangedWeight := preserves (candidateCoefficient rest) totals "candidate_vsigmoid_1" off
      (by change ("candidate_vsigmoid_1" : RegionName) ∉ (["candidate_vsum_11", "candidate_vmul_9", "candidate_vsum_12", "candidate_vmul_10", "candidate_vmul_11", "candidate_vreciprocal_1", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16"] : List RegionName); decide +kernel)
    have observed := cells.sigmoid off inside
    change routed.mem _ off = Cell.mk .real (store32 (sigmoid (off / 16) (off % 16))) at observed
    rw [row, col] at observed
    exact unchangedWeight.trans (unchangedTotals.trans observed)
  have rowDenominator :
      weighted.mem "candidate_vadd_1" groupRow = Cell.mk .real (store32 (PrepareScores.denominatorAt groupRow)) := by
    have unchangedTotals := preserves (candidateTotals rest) routed "candidate_vadd_1" groupRow
      (by change ("candidate_vadd_1" : RegionName) ∉ (["candidate_vsum_9", "candidate_vfloor_divide_2", "candidate_vclamp_min_2", "candidate_vadd_2", "candidate_vsum_10", "candidate_vfloor_divide_3", "candidate_vclamp_min_3"] : List RegionName); decide +kernel)
    have unchangedWeight := preserves (candidateCoefficient rest) totals "candidate_vadd_1" groupRow
      (by change ("candidate_vadd_1" : RegionName) ∉ (["candidate_vsum_11", "candidate_vmul_9", "candidate_vsum_12", "candidate_vmul_10", "candidate_vmul_11", "candidate_vreciprocal_1", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16"] : List RegionName); decide +kernel)
    exact unchangedWeight.trans (unchangedTotals.trans (cells.denominator groupRow (by decide)))
  have observation := GradientValues.candidate_gradient rest weighted rowSigmoid rowDenominator coeff observedExpert
  have pieces : Trace (model rest) bounds
      (RoutedCounts.code (RoutedCounts.candidate rest) ++
        (CertifiedStage.code (candidateTotals rest) ++
          (CertifiedStage.code (candidateCoefficient rest) ++ CertifiedStage.code (candidateGradient rest)))) sample done :=
    routeRun.concat ((CertifiedStage.traced (candidateTotals rest) routed).concat
      ((CertifiedStage.traced (candidateCoefficient rest) totals).concat
        (CertifiedStage.traced (candidateGradient rest) weighted)))
  have actual : Trace (model rest) bounds Kernels.candidate.surfaceBody sample done :=
    (candidate_source rest).symm ▸ pieces
  refine ⟨done, actual, ?_⟩
  rw [observed_index, ← witness_word]
  exact observation

#axiomsClean candidate_trace

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.WitnessExecution
