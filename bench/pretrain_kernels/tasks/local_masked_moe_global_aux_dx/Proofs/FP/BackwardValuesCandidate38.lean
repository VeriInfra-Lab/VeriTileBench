import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate38
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate45
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate46
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate47
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate48
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.LiteralValues

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues

open VeriTile Triton FP.Structural FP.PointwiseScratch
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord load_fp32 cast_real_identity)
open VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph (singleton_scatter_zero)
open CounterexampleInputs (model)
open CounterexampleWords (F32 fp32)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

theorem candidate38_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → Int) (y : Nat → Int)
    (read0 : ∀ j < 16, s.mem "candidate_vsum_2" j = Cell.mk .int ((x j)))
    (read1 : ∀ j < 16, s.mem "candidate_vsum_8" j = Cell.mk .int ((y j)))
    : (Backward.Candidate38.evaluate rest 16 s).val.mem "candidate_vadd_2" off.val =
      Cell.mk .int (((x off.val) + (y off.val))) := by
  have inside := off.isLt
  simp only [Backward.Candidate38.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "candidate_vadd_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem candidate45_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int)
    (read0 : ∀ j < 1, s.mem "candidate_vclamp_min_2" j = Cell.mk .int ((x j)))
    : (Backward.Candidate45.evaluate rest 1 s).val.mem "candidate_vmul_10" off.val =
      Cell.mk .int (((x 0) * 2)) := by
  have inside := off.isLt
  simp only [Backward.Candidate45.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "candidate_vmul_10" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  try rw [Int.mul_comm]

theorem candidate46_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int) (y : Nat → Int)
    (read0 : ∀ j < 1, s.mem "candidate_vmul_10" j = Cell.mk .int ((x j)))
    (read1 : ∀ j < 1, s.mem "candidate_vclamp_min_3" j = Cell.mk .int ((y j)))
    : (Backward.Candidate46.evaluate rest 1 s).val.mem "candidate_vmul_11" off.val =
      Cell.mk .int (((x 0) * (y 0))) := by
  have inside := off.isLt
  simp only [Backward.Candidate46.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "candidate_vmul_11" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem candidate47_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int)
    (read0 : ∀ j < 1, s.mem "candidate_vmul_11" j = Cell.mk .int ((x j)))
    : (Backward.Candidate47.evaluate rest 1 s).val.mem "candidate_vreciprocal_1" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (fp32 1) (integerWord (x 0)).f32)) := by
  have inside := off.isLt
  simp only [Backward.Candidate47.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "candidate_vreciprocal_1" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  change Cell.mk .real (store32 (FP.div .ieeeValue (integerWord 1).f32 (integerWord (x 0)).f32)) = _
  rw [LiteralValues.one_word]

theorem candidate48_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → F32)
    (read0 : ∀ j < 1, s.mem "candidate_vreciprocal_1" j = Cell.mk .real (store32 (x j)))
    : (Backward.Candidate48.evaluate rest 1 s).val.mem "candidate_vmul_12" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x 0) (fp32 (52 / 25)))) := by
  have inside := off.isLt
  simp only [Backward.Candidate48.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "candidate_vmul_12" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

#axiomsClean candidate38_value
#axiomsClean candidate45_value
#axiomsClean candidate46_value
#axiomsClean candidate47_value
#axiomsClean candidate48_value

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues
