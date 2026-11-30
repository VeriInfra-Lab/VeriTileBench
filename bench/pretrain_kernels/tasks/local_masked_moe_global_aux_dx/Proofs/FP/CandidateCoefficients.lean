import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailCandidateCoefficient
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.WitnessMath
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesCandidate38
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesCandidate50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesCandidate38

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CoefficientValues
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord)
open CounterexampleWords (F32 fp32 active counts originalWeight candidateWeight coefficient witness_row_active)
open CertifiedStage (kept_cell observed_cell execute)
open Tail WitnessMath

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem candidate_coefficient_from_steps (rest : Algebra Word)
    (s41 s42 s43 s44 s45 s46 s47 s48 s49 s50 s51 s52 : State Word)
    (link42 : s42 = (candidateStage42 rest).finish s41)
    (link43 : s43 = (candidateStage43 rest).finish s42)
    (link44 : s44 = (candidateStage44 rest).finish s43)
    (link45 : s45 = (candidateStage45 rest).finish s44)
    (link46 : s46 = (candidateStage46 rest).finish s45)
    (link47 : s47 = (candidateStage47 rest).finish s46)
    (link48 : s48 = (candidateStage48 rest).finish s47)
    (link49 : s49 = (candidateStage49 rest).finish s48)
    (link50 : s50 = (candidateStage50 rest).finish s49)
    (link51 : s51 = (candidateStage51 rest).finish s50)
    (link52 : s52 = (candidateStage52 rest).finish s51)
    (sizeRead : s41.mem "candidate_vclamp_min_2" 0 = Cell.mk .int groupSize)
    (normRead : s41.mem "candidate_vclamp_min_3" 0 = Cell.mk .int combinedSize)
    (weightRead : ∀ off : Fin 16, s41.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int))
    (enabledRead : ∀ off : Fin 32, s41.mem "candidate_vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val))
    : ∀ e : Fin 16, s52.mem "candidate_vmul_16" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.true e.val)) := by
  have result45 : s45.mem "candidate_vmul_10" 0 = Cell.mk .int (groupSize * 2) := by
    apply observed_cell (candidateStage45 rest) s44 s45 link45 "candidate_vmul_10" 0
    have sizeAt : s44.mem "candidate_vclamp_min_2" 0 = Cell.mk .int groupSize := by
      have through42 := (kept_cell (candidateStage42 rest) s41 s42 link42 "candidate_vclamp_min_2" 0
        (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vsum_11"; decide)).trans (sizeRead)
      have through43 := (kept_cell (candidateStage43 rest) s42 s43 link43 "candidate_vclamp_min_2" 0
        (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vmul_9"; decide)).trans (through42)
      have through44 := (kept_cell (candidateStage44 rest) s43 s44 link44 "candidate_vclamp_min_2" 0
        (by change ("candidate_vclamp_min_2" : RegionName) ≠ "candidate_vsum_12"; decide)).trans (through43)
      exact through44
    have value := BackwardValues.candidate45_value rest s44 0 (fun _ => groupSize)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using sizeAt)
    simpa only [candidateStage45, CertifiedStage.dense] using value
  have result46 : s46.mem "candidate_vmul_11" 0 = Cell.mk .int (divisor Bool.true) := by
    apply observed_cell (candidateStage46 rest) s45 s46 link46 "candidate_vmul_11" 0
    have normAt : s45.mem "candidate_vclamp_min_3" 0 = Cell.mk .int combinedSize := by
      have through42 := (kept_cell (candidateStage42 rest) s41 s42 link42 "candidate_vclamp_min_3" 0
        (by change ("candidate_vclamp_min_3" : RegionName) ≠ "candidate_vsum_11"; decide)).trans (normRead)
      have through43 := (kept_cell (candidateStage43 rest) s42 s43 link43 "candidate_vclamp_min_3" 0
        (by change ("candidate_vclamp_min_3" : RegionName) ≠ "candidate_vmul_9"; decide)).trans (through42)
      have through44 := (kept_cell (candidateStage44 rest) s43 s44 link44 "candidate_vclamp_min_3" 0
        (by change ("candidate_vclamp_min_3" : RegionName) ≠ "candidate_vsum_12"; decide)).trans (through43)
      have through45 := (kept_cell (candidateStage45 rest) s44 s45 link45 "candidate_vclamp_min_3" 0
        (by change ("candidate_vclamp_min_3" : RegionName) ≠ "candidate_vmul_10"; decide)).trans (through44)
      exact through45
    have value := BackwardValues.candidate46_value rest s45 0 (fun _ => groupSize * 2) (fun _ => combinedSize)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result45)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using normAt)
    simpa only [candidateStage46, CertifiedStage.dense, divisor, if_false, if_true] using value
  have result47 : s47.mem "candidate_vreciprocal_1" 0 = Cell.mk .real (store32 (FP.div .ieeeValue (fp32 1) (integerWord (divisor Bool.true)).f32)) := by
    apply observed_cell (candidateStage47 rest) s46 s47 link47 "candidate_vreciprocal_1" 0
    have value := BackwardValues.candidate47_value rest s46 0 (fun _ => divisor Bool.true)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result46)
    simpa only [candidateStage47, CertifiedStage.dense] using value
  have result48 : s48.mem "candidate_vmul_12" 0 = Cell.mk .real (store32 (sourceScale Bool.true)) := by
    apply observed_cell (candidateStage48 rest) s47 s48 link48 "candidate_vmul_12" 0
    have value := BackwardValues.candidate48_value rest s47 0 (fun _ => (FP.div .ieeeValue (fp32 1) (integerWord (divisor Bool.true)).f32))
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result47)
    simpa only [candidateStage48, CertifiedStage.dense, sourceScale] using value
  have result50 : s50.mem "candidate_vmul_14" 0 = Cell.mk .real (store32 (sourceScale Bool.true)) := by
    apply observed_cell (candidateStage50 rest) s49 s50 link50 "candidate_vmul_14" 0
    have scaleAt : s49.mem "candidate_vmul_12" 0 = Cell.mk .real (store32 (sourceScale Bool.true)) := by
      have through49 := (kept_cell (candidateStage49 rest) s48 s49 link49 "candidate_vmul_12" 0
        (by change ("candidate_vmul_12" : RegionName) ≠ "candidate_vmul_13"; decide)).trans (result48)
      exact through49
    have value := BackwardValues.candidate50_value rest s49 0 (fun _ => (sourceScale Bool.true))
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using scaleAt)
    simpa only [candidateStage50, CertifiedStage.dense, scale_identity] using value
  have result51 : ∀ off : Fin 16, s51.mem "candidate_vmul_15" off.val = Cell.mk .real (store32 (coefficient Bool.true off.val)) := by
    intro off
    apply observed_cell (candidateStage51 rest) s50 s51 link51 "candidate_vmul_15" off.val
    have weightAt : ∀ off : Fin 16, s50.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int) := by
      intro off
      have through42 := (kept_cell (candidateStage42 rest) s41 s42 link42 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vsum_11"; decide)).trans (weightRead off)
      have through43 := (kept_cell (candidateStage43 rest) s42 s43 link43 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_9"; decide)).trans (through42)
      have through44 := (kept_cell (candidateStage44 rest) s43 s44 link44 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vsum_12"; decide)).trans (through43)
      have through45 := (kept_cell (candidateStage45 rest) s44 s45 link45 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_10"; decide)).trans (through44)
      have through46 := (kept_cell (candidateStage46 rest) s45 s46 link46 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_11"; decide)).trans (through45)
      have through47 := (kept_cell (candidateStage47 rest) s46 s47 link47 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vreciprocal_1"; decide)).trans (through46)
      have through48 := (kept_cell (candidateStage48 rest) s47 s48 link48 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_12"; decide)).trans (through47)
      have through49 := (kept_cell (candidateStage49 rest) s48 s49 link49 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_13"; decide)).trans (through48)
      have through50 := (kept_cell (candidateStage50 rest) s49 s50 link50 "candidate_vadd_2" off.val
        (by change ("candidate_vadd_2" : RegionName) ≠ "candidate_vmul_14"; decide)).trans (through49)
      exact through50
    have value := BackwardValues.candidate51_value rest s50 off (fun _ => (sourceScale Bool.true)) (fun i => (counts i : Int))
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result50)
      (fun i h => weightAt ⟨i,h⟩)
    have combined : FP.mul .ieeeValue (sourceScale Bool.true) (candidateWeight off.val) = coefficient Bool.true off.val := by
      simpa only [Bool.false_eq_true, if_false, if_true] using final_coefficient Bool.true off.val
    rw [repr_count off] at value
    unfold candidateWeight at combined
    rw [combined] at value
    simpa only [candidateStage51, CertifiedStage.dense] using value
  have gateAt : ∀ off : Fin 32, s51.mem "candidate_vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val) := by
    intro off
    have through42 := (kept_cell (candidateStage42 rest) s41 s42 link42 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vsum_11"; decide)).trans (enabledRead off)
    have through43 := (kept_cell (candidateStage43 rest) s42 s43 link43 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_9"; decide)).trans (through42)
    have through44 := (kept_cell (candidateStage44 rest) s43 s44 link44 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vsum_12"; decide)).trans (through43)
    have through45 := (kept_cell (candidateStage45 rest) s44 s45 link45 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_10"; decide)).trans (through44)
    have through46 := (kept_cell (candidateStage46 rest) s45 s46 link46 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_11"; decide)).trans (through45)
    have through47 := (kept_cell (candidateStage47 rest) s46 s47 link47 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vreciprocal_1"; decide)).trans (through46)
    have through48 := (kept_cell (candidateStage48 rest) s47 s48 link48 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_12"; decide)).trans (through47)
    have through49 := (kept_cell (candidateStage49 rest) s48 s49 link49 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_13"; decide)).trans (through48)
    have through50 := (kept_cell (candidateStage50 rest) s49 s50 link50 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_14"; decide)).trans (through49)
    have through51 := (kept_cell (candidateStage51 rest) s50 s51 link51 "candidate_vbitwise_not_1" off.val
      (by change ("candidate_vbitwise_not_1" : RegionName) ≠ "candidate_vmul_15"; decide)).trans (through50)
    exact through51
  intro e
  let off : Fin 512 := ⟨groupRow * 16 + e.val, by
    unfold groupRow
    have inside := e.isLt
    omega⟩
  have row : off.val / 16 = groupRow := by dsimp [off]; have := e.isLt; omega
  have column : off.val % 16 = e.val := by dsimp [off]; have := e.isLt; omega
  apply observed_cell (candidateStage52 rest) s51 s52 link52 "candidate_vmul_16" off.val
  have value := BackwardValues.candidate52_value rest s51 off (coefficient Bool.true)
    (active Bool.true) (fun i h => result51 ⟨i,h⟩) (fun i h => gateAt ⟨i,h⟩)
    (by rw [row]; exact witness_row_active)
  have masked := masked_coefficient Bool.true e
  simp [groupRow, witness_row_active] at masked
  rw [column, masked] at value
  simpa only [candidateStage52, CertifiedStage.dense] using value

theorem candidate_coefficients (rest : Algebra Word) (s41 : State Word)
    (sizeRead : s41.mem "candidate_vclamp_min_2" 0 = Cell.mk .int groupSize)
    (normRead : s41.mem "candidate_vclamp_min_3" 0 = Cell.mk .int combinedSize)
    (weightRead : ∀ off : Fin 16, s41.mem "candidate_vadd_2" off.val = Cell.mk .int (counts off.val : Int))
    (enabledRead : ∀ off : Fin 32, s41.mem "candidate_vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val))
    : ∀ e : Fin 16, (execute (candidateCoefficient rest) s41).mem "candidate_vmul_16" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.true e.val)) := by
  let s42 := (candidateStage42 rest).finish s41
  let s43 := (candidateStage43 rest).finish s42
  let s44 := (candidateStage44 rest).finish s43
  let s45 := (candidateStage45 rest).finish s44
  let s46 := (candidateStage46 rest).finish s45
  let s47 := (candidateStage47 rest).finish s46
  let s48 := (candidateStage48 rest).finish s47
  let s49 := (candidateStage49 rest).finish s48
  let s50 := (candidateStage50 rest).finish s49
  let s51 := (candidateStage51 rest).finish s50
  let s52 := (candidateStage52 rest).finish s51
  have observed := candidate_coefficient_from_steps rest s41 s42 s43 s44 s45 s46 s47 s48 s49 s50 s51 s52
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl sizeRead normRead weightRead enabledRead
  have exactState : execute (candidateCoefficient rest) s41 = s52 := by
    unfold candidateCoefficient
    simp only [execute]
    dsimp only [s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42]
  let atState := fun (final : State Word) => ∀ e : Fin 16, final.mem "candidate_vmul_16" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.true e.val))
  exact Eq.mpr (congrArg atState exactState) observed

#axiomsClean candidate_coefficients

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CoefficientValues
