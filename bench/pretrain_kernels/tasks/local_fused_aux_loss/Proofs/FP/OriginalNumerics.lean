import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Original
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Scale

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

structure WitnessInputs (rows cols : Nat) (s : State Carrier) : Prop where
  matrix : ∀ (i : Fin rows) (j : Fin cols),
    Cell.read .real (s.mem "input0" (i.val * cols + j.val)) = first i.val j.val
  weights : ∀ j : Fin cols, Cell.read .real (s.mem "input1" j.val) = weight j.val
  configuration : s.mem "configurationSmCount" 0 = Cell.mk .nat 1

theorem originalColumn_zero (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) (i : TileIndex [cols]) :
    originalColumn (model rest q) (tail+3) cols s i = zero := by
  change narrow ((List.finRange (tail+3)).foldl (fun acc j => add32 acc
    (Cell.read .real (s.mem "input0" (j.val*cols+i.1.val)))) zero) = zero
  simp only [data.matrix, ordered_column]
  rfl

theorem originalWeight_zero (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) (i : TileIndex [cols]) :
    originalWeight (model rest q) (tail+3) cols s i = zero := by
  unfold originalWeight
  rw [originalColumn_zero rest q tail cols s data i, data.weights]
  change narrow (mul32 zero (weight i.1.val)) = zero
  rw [apply_weight_zero]
  rfl

theorem all_zero_sum (cols : Nat) :
    (List.finRange cols).foldl (fun acc _ => add32 acc zero) zero = zero :=
  fold_fixed _ _ _ (fun _ _ => add32_zero_zero)

theorem original_scalar_zero (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) (law : ScaleLaw q) :
    originalScalar (model rest q) (tail+3) cols (q : ℝ) s = zero := by
  unfold originalScalar
  rw [literal_scale rest q law.nonzeroReal]
  simp only [originalWeight_zero rest q tail cols s data]
  change narrow (narrow (mul32 (narrow ((List.finRange cols).foldl
    (fun acc _ => add32 acc zero) zero)) (scaleWord q))) = zero
  rw [all_zero_sum]
  change narrow (narrow (mul32 zero (scaleWord q))) = zero
  rw [law.scaleZero]
  rfl

#axiomsClean originalColumn_zero
#axiomsClean originalWeight_zero
#axiomsClean all_zero_sum
#axiomsClean original_scalar_zero
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
