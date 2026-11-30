import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal51
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal52
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal54
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal55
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

theorem original50_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int) (y : Nat → Int)
    (read0 : ∀ j < 1, s.mem "vmul_12" j = Cell.mk .int ((x j)))
    (read1 : ∀ j < 1, s.mem "vclamp_min_3" j = Cell.mk .int ((y j)))
    : (Backward.Original50.evaluate rest 1 s).val.mem "vmul_13" off.val =
      Cell.mk .int (((x 0) * (y 0))) := by
  have inside := off.isLt
  simp only [Backward.Original50.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vmul_13" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original51_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → Int)
    (read0 : ∀ j < 1, s.mem "vmul_13" j = Cell.mk .int ((x j)))
    : (Backward.Original51.evaluate rest 1 s).val.mem "vreciprocal_1" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (fp32 1) (integerWord (x 0)).f32)) := by
  have inside := off.isLt
  simp only [Backward.Original51.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vreciprocal_1" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  change Cell.mk .real (store32 (FP.div .ieeeValue (integerWord 1).f32 (integerWord (x 0)).f32)) = _
  rw [LiteralValues.one_word]

theorem original52_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → F32)
    (read0 : ∀ j < 1, s.mem "vreciprocal_1" j = Cell.mk .real (store32 (x j)))
    : (Backward.Original52.evaluate rest 1 s).val.mem "vmul_14" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x 0) (fp32 (52 / 25)))) := by
  have inside := off.isLt
  simp only [Backward.Original52.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vmul_14" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original54_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → F32)
    (read0 : ∀ j < 1, s.mem "vmul_14" j = Cell.mk .real (store32 (x j)))
    : (Backward.Original54.evaluate rest 1 s).val.mem "vmul_16" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (fp32 1) (x 0))) := by
  have inside := off.isLt
  simp only [Backward.Original54.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "vmul_16" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  change Cell.mk .real (store32 (FP.mul .ieeeValue (integerWord 1).f32 (x 0))) = _
  rw [LiteralValues.one_word]

theorem original55_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 1, s.mem "vmul_16" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 16, s.mem "vmul_10" j = Cell.mk .real (store32 (y j)))
    : (Backward.Original55.evaluate rest 16 s).val.mem "vmul_17" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x 0) (y off.val))) := by
  have inside := off.isLt
  simp only [Backward.Original55.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "vmul_17" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

#axiomsClean original50_value
#axiomsClean original51_value
#axiomsClean original52_value
#axiomsClean original54_value
#axiomsClean original55_value

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues
