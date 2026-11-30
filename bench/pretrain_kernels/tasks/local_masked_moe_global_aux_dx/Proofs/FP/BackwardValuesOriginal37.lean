import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal37
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal40
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal43
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal44
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal49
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

theorem original37_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → Int) (y : Nat → Int)
    (read0 : ∀ j < 16, s.mem "vsum_2" j = Cell.mk .int ((x j)))
    (read1 : ∀ j < 16, s.mem "vsum_8" j = Cell.mk .int ((y j)))
    : (Backward.Original37.evaluate rest 16 s).val.mem "vadd_2" off.val =
      Cell.mk .int (((x off.val) + (y off.val))) := by
  have inside := off.isLt
  simp only [Backward.Original37.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "vadd_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original40_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int)
    (read0 : ∀ j < 1, s.mem "vfloor_divide_2" j = Cell.mk .int ((x j)))
    : (Backward.Original40.evaluate rest 1 s).val.mem "vmul_9" off.val =
      Cell.mk .int (((x 0) * 2)) := by
  have inside := off.isLt
  simp only [Backward.Original40.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vmul_9" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  try rw [Int.mul_comm]

theorem original43_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → Int)
    (read0 : ∀ j < 16, s.mem "vadd_2" j = Cell.mk .int ((x j)))
    : (Backward.Original43.evaluate rest 16 s).val.mem "vdiv_5" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (integerWord (x off.val)).f32 (integerWord 2).f32)) := by
  have inside := off.isLt
  simp only [Backward.Original43.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "vdiv_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original44_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 16, s.mem "vdiv_5" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 1, s.mem "vdiv_4" j = Cell.mk .real (store32 (y j)))
    : (Backward.Original44.evaluate rest 16 s).val.mem "vmul_10" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x off.val) (y 0))) := by
  have inside := off.isLt
  simp only [Backward.Original44.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "vmul_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original49_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int)
    (read0 : ∀ j < 1, s.mem "vclamp_min_3" j = Cell.mk .int ((x j)))
    : (Backward.Original49.evaluate rest 1 s).val.mem "vmul_12" off.val =
      Cell.mk .int (((x 0) * 2)) := by
  have inside := off.isLt
  simp only [Backward.Original49.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vmul_12" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  try rw [Int.mul_comm]

#axiomsClean original37_value
#axiomsClean original40_value
#axiomsClean original43_value
#axiomsClean original44_value
#axiomsClean original49_value

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues
