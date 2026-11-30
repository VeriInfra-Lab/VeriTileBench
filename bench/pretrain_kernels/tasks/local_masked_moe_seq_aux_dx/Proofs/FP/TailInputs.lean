import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.PrefixTrace
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailOriginalScale
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailOriginalLoss
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailOriginalGradient
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailCandidateBeforeCount
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailCandidateLoss
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailCandidateGradient
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CountValues
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CoefficientValues

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (originalCoefficient candidateCoefficient)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

def originalGradientInputs (rest : Algebra Word) : List ComputeStmt :=
  Prefix.code Prefix.originalRegions ++ CountStage.code CountStage.originalNames ++
    code (originalScaleSteps rest) ++ code (originalLossSteps rest)

def candidateGradientInputs (rest : Algebra Word) : List ComputeStmt :=
  Prefix.code Prefix.candidateRegions ++ code (candidateBeforeCountSteps rest) ++
    CountStage.code CountStage.candidateNames ++ code (candidateLossSteps rest)

theorem original_exact (rest : Algebra Word) :
    (VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.Kernels.original).surfaceBody =
      originalGradientInputs rest ++ code (originalGradientSteps rest) := by
  simp only [Prefix.original_split, originalGradientInputs, List.append_assoc] <;> rfl

theorem candidate_exact (rest : Algebra Word) :
    (VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.Kernels.candidate).surfaceBody =
      candidateGradientInputs rest ++ code (candidateGradientSteps rest) := by
  simp only [Prefix.candidate_split, candidateGradientInputs, List.append_assoc] <;> rfl

structure GradientInputs (s : State Word) (coefficient sigmoid denom enabled : RegionName)
    (coefficientValue : Nat → FP.Value .fp32) : Prop where
  coeff : ∀ lane < 16, s.mem coefficient (48 + lane) =
    Cell.mk .real (store32 (coefficientValue (expertCount lane)))
  sig : ∀ i < 512, s.mem sigmoid i = Cell.mk .real (store32 (witnessSigmoid i))
  normalization : ∀ row < 32, s.mem denom row =
    Cell.mk .real (store32 (Normalize.denominatorAt row))
  active : ∀ row < 32, s.mem enabled row = Cell.mk .bool (Routing.active row)

private theorem preserve_single {s t : State Word} (region : RegionName) (size : Nat)
    (frame : Frames [(region, size)] s t) (r : RegionName) (i : Nat) (other : r ≠ region) :
    t.mem r i = s.mem r i := by
  apply frame
  intro w hw
  rw [List.mem_singleton] at hw
  subst w
  exact Or.inl other

theorem original_inputs (rest : Algebra Word) :
    ∃ t, Trace (model rest) bounds (originalGradientInputs rest) sample t ∧
      GradientInputs t "vmul_6" "vsigmoid" "vadd" "vbitwise_not" originalCoefficient := by
  obtain ⟨prefixState, prefixTrace, _, counts, _, sigmoids, denominators, enabled⟩ :=
    Prefix.execute rest Prefix.originalRegions Prefix.original_fits
  let scale := originalScaleSteps rest
  let loss := originalLossSteps rest
  obtain ⟨counted, totalTrace, totals, frame⟩ := counter rest CountStage.originalNames
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) prefixState
  have before := last_count_cells prefixState CountStage.originalNames.source counts
  have total : counted.mem "vsum_3" 3 = Cell.mk .int 12 := by
    have written := totals (3 : Fin 4)
    change counted.mem "vsum_3" 3 =
      Cell.mk .int (CountStage.total CountStage.originalNames prefixState 3 16) at written
    rw [last_total CountStage.originalNames prefixState before] at written
    exact written
  have afterCounts (lane : Nat) (inside : lane < 16) :
      counted.mem "vsum_2" (48 + lane) = Cell.mk .int (Int.ofNat (expertCount lane)) :=
    (preserve_single _ _ frame "vsum_2" _ (of_decide_eq_true rfl)).trans (before lane inside)
  have coefficient := original_coefficients rest counted total afterCounts
  have preserved (r : RegionName) (off : Nat)
      (counterFrame : r ≠ CountStage.originalNames.destination)
      (scaleFrame : r ∉ (scale.map Stage.write).map Prod.fst)
      (lossFrame : r ∉ (loss.map Stage.write).map Prod.fst) :
      (execute loss (execute scale counted)).mem r off = prefixState.mem r off := by
    exact (preserve loss _ r off lossFrame).trans
      ((preserve scale _ r off scaleFrame).trans
        (preserve_single _ _ frame r off counterFrame))
  refine ⟨execute loss (execute scale counted),
    ((prefixTrace.concat totalTrace).concat (traced scale counted)).concat (traced loss _),
    ⟨coefficient, ?_, ?_, ?_⟩⟩
  · intro i inside
    exact (preserved "vsigmoid" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (sigmoids i inside)
  · intro i inside
    exact (preserved "vadd" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (denominators i inside)
  · intro i inside
    exact (preserved "vbitwise_not" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (enabled i inside)

theorem candidate_inputs (rest : Algebra Word) :
    ∃ t, Trace (model rest) bounds (candidateGradientInputs rest) sample t ∧
      GradientInputs t "candidate_vmul_6" "candidate_vsigmoid" "candidate_vadd"
        "candidate_vbitwise_not" candidateCoefficient := by
  obtain ⟨prefixState, prefixTrace, _, counts, _, sigmoids, denominators, enabled⟩ :=
    Prefix.execute rest Prefix.candidateRegions Prefix.candidate_fits
  let beforeCount := candidateBeforeCountSteps rest
  let loss := candidateLossSteps rest
  let middle := execute beforeCount prefixState
  obtain ⟨counted, totalTrace, totals, frame⟩ := counter rest CountStage.candidateNames
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) middle
  have before (lane : Nat) (inside : lane < 16) :
      middle.mem CountStage.candidateNames.source (48 + lane) =
        Cell.mk .int (Int.ofNat (expertCount lane)) :=
    (preserve beforeCount prefixState CountStage.candidateNames.source _ (of_decide_eq_true rfl)).trans
      (last_count_cells prefixState CountStage.candidateNames.source counts lane inside)
  have total : counted.mem "candidate_vsum_4" 3 = Cell.mk .int 12 := by
    have written := totals (3 : Fin 4)
    change counted.mem "candidate_vsum_4" 3 =
      Cell.mk .int (CountStage.total CountStage.candidateNames middle 3 16) at written
    rw [last_total CountStage.candidateNames middle before] at written
    exact written
  have afterCounts (lane : Nat) (inside : lane < 16) :
      counted.mem "candidate_vsum_2" (48 + lane) = Cell.mk .int (Int.ofNat (expertCount lane)) :=
    (preserve_single _ _ frame "candidate_vsum_2" _ (of_decide_eq_true rfl)).trans (before lane inside)
  have coefficient := candidate_coefficients rest counted total afterCounts
  have preserved (r : RegionName) (off : Nat)
      (beforeFrame : r ∉ (beforeCount.map Stage.write).map Prod.fst)
      (counterFrame : r ≠ CountStage.candidateNames.destination)
      (lossFrame : r ∉ (loss.map Stage.write).map Prod.fst) :
      (execute loss counted).mem r off = prefixState.mem r off := by
    exact (preserve loss _ r off lossFrame).trans
      ((preserve_single _ _ frame r off counterFrame).trans (preserve beforeCount prefixState r off beforeFrame))
  refine ⟨execute loss counted, ((prefixTrace.concat (traced beforeCount prefixState)).concat totalTrace).concat
    (traced loss counted), ⟨coefficient, ?_, ?_, ?_⟩⟩
  · intro i inside
    exact (preserved "candidate_vsigmoid" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (sigmoids i inside)
  · intro i inside
    exact (preserved "candidate_vadd" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (denominators i inside)
  · intro i inside
    exact (preserved "candidate_vbitwise_not" i (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)).trans
      (enabled i inside)

#axiomsClean original_exact
#axiomsClean candidate_exact
#axiomsClean original_inputs
#axiomsClean candidate_inputs

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
