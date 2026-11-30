import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.TailOriginalCoefficient
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.WitnessMath
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesOriginal37
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesOriginal50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardValuesOriginal56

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

private theorem original_coefficient_from_steps (rest : Algebra Word)
    (s45 s46 s47 s48 s49 s50 s51 s52 s53 s54 s55 s56 : State Word)
    (link46 : s46 = (originalStage46 rest).finish s45)
    (link47 : s47 = (originalStage47 rest).finish s46)
    (link48 : s48 = (originalStage48 rest).finish s47)
    (link49 : s49 = (originalStage49 rest).finish s48)
    (link50 : s50 = (originalStage50 rest).finish s49)
    (link51 : s51 = (originalStage51 rest).finish s50)
    (link52 : s52 = (originalStage52 rest).finish s51)
    (link53 : s53 = (originalStage53 rest).finish s52)
    (link54 : s54 = (originalStage54 rest).finish s53)
    (link55 : s55 = (originalStage55 rest).finish s54)
    (link56 : s56 = (originalStage56 rest).finish s55)
    (sizeRead : s45.mem "vclamp_min_3" 0 = Cell.mk .int groupSize)
    (normRead : s45.mem "vclamp_min_3" 0 = Cell.mk .int groupSize)
    (weightRead : ∀ off : Fin 16, s45.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val)))
    (enabledRead : ∀ off : Fin 32, s45.mem "vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val))
    : ∀ e : Fin 16, s56.mem "vmul_18" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.false e.val)) := by
  have result49 : s49.mem "vmul_12" 0 = Cell.mk .int (groupSize * 2) := by
    apply observed_cell (originalStage49 rest) s48 s49 link49 "vmul_12" 0
    have sizeAt : s48.mem "vclamp_min_3" 0 = Cell.mk .int groupSize := by
      have through46 := (kept_cell (originalStage46 rest) s45 s46 link46 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vsum_11"; decide)).trans (sizeRead)
      have through47 := (kept_cell (originalStage47 rest) s46 s47 link47 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vmul_11"; decide)).trans (through46)
      have through48 := (kept_cell (originalStage48 rest) s47 s48 link48 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vsum_12"; decide)).trans (through47)
      exact through48
    have value := BackwardValues.original49_value rest s48 0 (fun _ => groupSize)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using sizeAt)
    simpa only [originalStage49, CertifiedStage.dense] using value
  have result50 : s50.mem "vmul_13" 0 = Cell.mk .int (divisor Bool.false) := by
    apply observed_cell (originalStage50 rest) s49 s50 link50 "vmul_13" 0
    have normAt : s49.mem "vclamp_min_3" 0 = Cell.mk .int groupSize := by
      have through46 := (kept_cell (originalStage46 rest) s45 s46 link46 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vsum_11"; decide)).trans (normRead)
      have through47 := (kept_cell (originalStage47 rest) s46 s47 link47 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vmul_11"; decide)).trans (through46)
      have through48 := (kept_cell (originalStage48 rest) s47 s48 link48 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vsum_12"; decide)).trans (through47)
      have through49 := (kept_cell (originalStage49 rest) s48 s49 link49 "vclamp_min_3" 0
        (by change ("vclamp_min_3" : RegionName) ≠ "vmul_12"; decide)).trans (through48)
      exact through49
    have value := BackwardValues.original50_value rest s49 0 (fun _ => groupSize * 2) (fun _ => groupSize)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result49)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using normAt)
    simpa only [originalStage50, CertifiedStage.dense, divisor, Bool.false_eq_true, if_false, if_true] using value
  have result51 : s51.mem "vreciprocal_1" 0 = Cell.mk .real (store32 (FP.div .ieeeValue (fp32 1) (integerWord (divisor Bool.false)).f32)) := by
    apply observed_cell (originalStage51 rest) s50 s51 link51 "vreciprocal_1" 0
    have value := BackwardValues.original51_value rest s50 0 (fun _ => divisor Bool.false)
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result50)
    simpa only [originalStage51, CertifiedStage.dense] using value
  have result52 : s52.mem "vmul_14" 0 = Cell.mk .real (store32 (sourceScale Bool.false)) := by
    apply observed_cell (originalStage52 rest) s51 s52 link52 "vmul_14" 0
    have value := BackwardValues.original52_value rest s51 0 (fun _ => (FP.div .ieeeValue (fp32 1) (integerWord (divisor Bool.false)).f32))
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result51)
    simpa only [originalStage52, CertifiedStage.dense, sourceScale] using value
  have result54 : s54.mem "vmul_16" 0 = Cell.mk .real (store32 (sourceScale Bool.false)) := by
    apply observed_cell (originalStage54 rest) s53 s54 link54 "vmul_16" 0
    have scaleAt : s53.mem "vmul_14" 0 = Cell.mk .real (store32 (sourceScale Bool.false)) := by
      have through53 := (kept_cell (originalStage53 rest) s52 s53 link53 "vmul_14" 0
        (by change ("vmul_14" : RegionName) ≠ "vmul_15"; decide)).trans (result52)
      exact through53
    have value := BackwardValues.original54_value rest s53 0 (fun _ => (sourceScale Bool.false))
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using scaleAt)
    simpa only [originalStage54, CertifiedStage.dense, scale_identity] using value
  have result55 : ∀ off : Fin 16, s55.mem "vmul_17" off.val = Cell.mk .real (store32 (coefficient Bool.false off.val)) := by
    intro off
    apply observed_cell (originalStage55 rest) s54 s55 link55 "vmul_17" off.val
    have weightAt : ∀ off : Fin 16, s54.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val)) := by
      intro off
      have through46 := (kept_cell (originalStage46 rest) s45 s46 link46 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vsum_11"; decide)).trans (weightRead off)
      have through47 := (kept_cell (originalStage47 rest) s46 s47 link47 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_11"; decide)).trans (through46)
      have through48 := (kept_cell (originalStage48 rest) s47 s48 link48 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vsum_12"; decide)).trans (through47)
      have through49 := (kept_cell (originalStage49 rest) s48 s49 link49 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_12"; decide)).trans (through48)
      have through50 := (kept_cell (originalStage50 rest) s49 s50 link50 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_13"; decide)).trans (through49)
      have through51 := (kept_cell (originalStage51 rest) s50 s51 link51 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vreciprocal_1"; decide)).trans (through50)
      have through52 := (kept_cell (originalStage52 rest) s51 s52 link52 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_14"; decide)).trans (through51)
      have through53 := (kept_cell (originalStage53 rest) s52 s53 link53 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_15"; decide)).trans (through52)
      have through54 := (kept_cell (originalStage54 rest) s53 s54 link54 "vmul_10" off.val
        (by change ("vmul_10" : RegionName) ≠ "vmul_16"; decide)).trans (through53)
      exact through54
    have value := BackwardValues.original55_value rest s54 off (fun _ => (sourceScale Bool.false)) originalWeight
      (fun i inside => by
        have zero : i = 0 := by omega
        simpa only [zero] using result54)
      (fun i h => weightAt ⟨i,h⟩)
    have combined : FP.mul .ieeeValue (sourceScale Bool.false) (originalWeight off.val) = coefficient Bool.false off.val := by
      simpa only [Bool.false_eq_true, if_false, if_true] using final_coefficient Bool.false off.val
    rw [combined] at value
    simpa only [originalStage55, CertifiedStage.dense] using value
  have gateAt : ∀ off : Fin 32, s55.mem "vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val) := by
    intro off
    have through46 := (kept_cell (originalStage46 rest) s45 s46 link46 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vsum_11"; decide)).trans (enabledRead off)
    have through47 := (kept_cell (originalStage47 rest) s46 s47 link47 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_11"; decide)).trans (through46)
    have through48 := (kept_cell (originalStage48 rest) s47 s48 link48 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vsum_12"; decide)).trans (through47)
    have through49 := (kept_cell (originalStage49 rest) s48 s49 link49 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_12"; decide)).trans (through48)
    have through50 := (kept_cell (originalStage50 rest) s49 s50 link50 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_13"; decide)).trans (through49)
    have through51 := (kept_cell (originalStage51 rest) s50 s51 link51 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vreciprocal_1"; decide)).trans (through50)
    have through52 := (kept_cell (originalStage52 rest) s51 s52 link52 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_14"; decide)).trans (through51)
    have through53 := (kept_cell (originalStage53 rest) s52 s53 link53 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_15"; decide)).trans (through52)
    have through54 := (kept_cell (originalStage54 rest) s53 s54 link54 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_16"; decide)).trans (through53)
    have through55 := (kept_cell (originalStage55 rest) s54 s55 link55 "vbitwise_not_1" off.val
      (by change ("vbitwise_not_1" : RegionName) ≠ "vmul_17"; decide)).trans (through54)
    exact through55
  intro e
  let off : Fin 512 := ⟨groupRow * 16 + e.val, by
    unfold groupRow
    have inside := e.isLt
    omega⟩
  have row : off.val / 16 = groupRow := by dsimp [off]; have := e.isLt; omega
  have column : off.val % 16 = e.val := by dsimp [off]; have := e.isLt; omega
  apply observed_cell (originalStage56 rest) s55 s56 link56 "vmul_18" off.val
  have value := BackwardValues.original56_value rest s55 off (coefficient Bool.false)
    (active Bool.true) (fun i h => result55 ⟨i,h⟩) (fun i h => gateAt ⟨i,h⟩)
    (by rw [row]; exact witness_row_active)
  have masked := masked_coefficient Bool.false e
  simp [groupRow, witness_row_active] at masked
  rw [column, masked] at value
  simpa only [originalStage56, CertifiedStage.dense] using value

theorem original_coefficients (rest : Algebra Word) (s45 : State Word)
    (sizeRead : s45.mem "vclamp_min_3" 0 = Cell.mk .int groupSize)
    (normRead : s45.mem "vclamp_min_3" 0 = Cell.mk .int groupSize)
    (weightRead : ∀ off : Fin 16, s45.mem "vmul_10" off.val = Cell.mk .real (store32 (originalWeight off.val)))
    (enabledRead : ∀ off : Fin 32, s45.mem "vbitwise_not_1" off.val = Cell.mk .bool (active Bool.true off.val))
    : ∀ e : Fin 16, (execute (originalCoefficient rest) s45).mem "vmul_18" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.false e.val)) := by
  let s46 := (originalStage46 rest).finish s45
  let s47 := (originalStage47 rest).finish s46
  let s48 := (originalStage48 rest).finish s47
  let s49 := (originalStage49 rest).finish s48
  let s50 := (originalStage50 rest).finish s49
  let s51 := (originalStage51 rest).finish s50
  let s52 := (originalStage52 rest).finish s51
  let s53 := (originalStage53 rest).finish s52
  let s54 := (originalStage54 rest).finish s53
  let s55 := (originalStage55 rest).finish s54
  let s56 := (originalStage56 rest).finish s55
  have observed := original_coefficient_from_steps rest s45 s46 s47 s48 s49 s50 s51 s52 s53 s54 s55 s56
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl sizeRead normRead weightRead enabledRead
  have exactState : execute (originalCoefficient rest) s45 = s56 := by
    unfold originalCoefficient
    simp only [execute]
    dsimp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46]
  let atState := fun (final : State Word) => ∀ e : Fin 16, final.mem "vmul_18" (groupRow * 16 + e.val) = Cell.mk .real (store32 (coefficient Bool.false e.val))
  exact Eq.mpr (congrArg atState exactState) observed

#axiomsClean original_coefficients

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.CoefficientValues
