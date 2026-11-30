import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.NormalizationStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (lastSigmoid selectedSigmoid normalizer zero)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def sigmoidRow (last : Bool) : List (FP.Value .fp32) :=
  if last then lastSigmoid else selectedSigmoid

def scoreAt (last : Bool) (lane : Fin 16) : FP.Value .fp32 :=
  FP.div .ieeeValue ((sigmoidRow last).getD lane.val zero) (normalizer (sigmoidRow last))

theorem witness_sigmoid_row (row : Nat) (lane : Fin 16) :
    witnessSigmoid (row * 16 + lane.val) = (sigmoidRow (decide (row = 29))).getD lane.val zero := by
  have bounded := lane.isLt
  have rowIndex : (row * 16 + lane.val) / 16 = row := by omega
  have laneIndex : (row * 16 + lane.val) % 16 = lane.val := by omega
  simp [witnessSigmoid, sigmoidRow, rowIndex, laneIndex, zero]

private theorem norm_for_pattern (last : Bool) :
    FP.add .ieeeValue ((List.finRange 16).foldl
      (fun acc lane => FP.add .ieeeValue acc ((sigmoidRow last).getD lane.val zero))
      (FP.Value.zero .fp32)) epsilon = normalizer (sigmoidRow last) := by
  cases last <;> decide +kernel

theorem ordered_normalizer (row : Nat) :
    FP.add .ieeeValue (orderedRowSum row witnessSigmoid) epsilon =
      normalizer (sigmoidRow (decide (row = 29))) := by
  unfold orderedRowSum
  simp only [witness_sigmoid_row]
  exact norm_for_pattern _

theorem score_is_finite (last : Bool) (lane : Fin 16) :
    FP.eq .ieeeValue (scoreAt last lane) (scoreAt last lane) = Bool.true := by
  cases last <;> fin_cases lane <;> decide +kernel

#axiomsClean witness_sigmoid_row
#axiomsClean ordered_normalizer
#axiomsClean score_is_finite

end VeriTile.Triton.FP.MaskedSeqAuxBackward
