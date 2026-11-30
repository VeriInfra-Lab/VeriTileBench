import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleWords
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.Normalizer

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CountSources

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx
open VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.StageSources
open CounterexampleWords

noncomputable section
set_option maxRecDepth 23000

def originalGroupSum : TokenCount.Names :=
  ⟨"vsum_8", "vsum_9", "r35_z", "r35_value", "r35_lane", by decide, by decide, by decide⟩

theorem originalGroupSum_source : originalStages[35]! =
    TokenCount.code originalGroupSum := rfl

def originalGroupHalf : Normalizer.Names :=
  ⟨"vsum_9", "vfloor_divide_2", "r36_z", "r36_value", by decide⟩

theorem originalGroupHalf_source : originalStages[36]! =
    Normalizer.code .half originalGroupHalf := rfl

def originalCombinedSum : TokenCount.Names :=
  ⟨"vadd_2", "vsum_10", "r38_z", "r38_value", "r38_lane", by decide, by decide, by decide⟩

theorem originalCombinedSum_source : originalStages[38]! =
    TokenCount.code originalCombinedSum := rfl

def originalCombinedHalf : Normalizer.Names :=
  ⟨"vsum_10", "vfloor_divide_3", "r39_z", "r39_value", by decide⟩

theorem originalCombinedHalf_source : originalStages[39]! =
    Normalizer.code .half originalCombinedHalf := rfl

def originalCombinedClamp : Normalizer.Names :=
  ⟨"vfloor_divide_3", "vclamp_min_2", "r41_z", "r41_value", by decide⟩

theorem originalCombinedClamp_source : originalStages[41]! =
    Normalizer.code .clampAtOne originalCombinedClamp := rfl

def originalGroupClamp : Normalizer.Names :=
  ⟨"vfloor_divide_2", "vclamp_min_3", "r45_z", "r45_value", by decide⟩

theorem originalGroupClamp_source : originalStages[45]! =
    Normalizer.code .clampAtOne originalGroupClamp := rfl

def candidateGroupSum : TokenCount.Names :=
  ⟨"candidate_vsum_8", "candidate_vsum_9", "r35_z", "r35_value", "r35_lane", by decide, by decide, by decide⟩

theorem candidateGroupSum_source : candidateStages[35]! =
    TokenCount.code candidateGroupSum := rfl

def candidateGroupHalf : Normalizer.Names :=
  ⟨"candidate_vsum_9", "candidate_vfloor_divide_2", "r36_z", "r36_value", by decide⟩

theorem candidateGroupHalf_source : candidateStages[36]! =
    Normalizer.code .half candidateGroupHalf := rfl

def candidateGroupClamp : Normalizer.Names :=
  ⟨"candidate_vfloor_divide_2", "candidate_vclamp_min_2", "r37_z", "r37_value", by decide⟩

theorem candidateGroupClamp_source : candidateStages[37]! =
    Normalizer.code .clampAtOne candidateGroupClamp := rfl

def candidateCombinedSum : TokenCount.Names :=
  ⟨"candidate_vadd_2", "candidate_vsum_10", "r39_z", "r39_value", "r39_lane", by decide, by decide, by decide⟩

theorem candidateCombinedSum_source : candidateStages[39]! =
    TokenCount.code candidateCombinedSum := rfl

def candidateCombinedHalf : Normalizer.Names :=
  ⟨"candidate_vsum_10", "candidate_vfloor_divide_3", "r40_z", "r40_value", by decide⟩

theorem candidateCombinedHalf_source : candidateStages[40]! =
    Normalizer.code .half candidateCombinedHalf := rfl

def candidateCombinedClamp : Normalizer.Names :=
  ⟨"candidate_vfloor_divide_3", "candidate_vclamp_min_3", "r41_z", "r41_value", by decide⟩

theorem candidateCombinedClamp_source : candidateStages[41]! =
    Normalizer.code .clampAtOne candidateCombinedClamp := rfl

def sumPrefix (value : Nat → Int) (n : Nat) : Int :=
  (List.range n).foldl (fun acc i => acc + value i) 0

theorem total_of_cells {α : Type} [Inhabited α] (names : TokenCount.Names) (s : State α)
    (value : Nat → Int) (cells : ∀ i < 16, (s.mem names.source i).read .int = value i)
    (n : Nat) (fit : n ≤ 16) : TokenCount.total names s n = sumPrefix value n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [TokenCount.total_succ, ih (by omega), cells k (by omega)]
    simp [sumPrefix, List.range_succ, List.foldl_append]

theorem group_total : sumPrefix (fun expert => (count Bool.true expert : Int)) 16 = 16 := by
  decide +kernel

theorem combined_total : sumPrefix (fun expert => (counts expert : Int)) 16 = 36 := by
  decide +kernel

#axiomsClean originalGroupSum_source
#axiomsClean originalGroupHalf_source
#axiomsClean originalCombinedSum_source
#axiomsClean originalCombinedHalf_source
#axiomsClean originalCombinedClamp_source
#axiomsClean originalGroupClamp_source
#axiomsClean candidateGroupSum_source
#axiomsClean candidateGroupHalf_source
#axiomsClean candidateGroupClamp_source
#axiomsClean candidateCombinedSum_source
#axiomsClean candidateCombinedHalf_source
#axiomsClean candidateCombinedClamp_source
#axiomsClean total_of_cells
#axiomsClean group_total
#axiomsClean combined_total

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CountSources
