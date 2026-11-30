import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal56
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal57
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal58
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal59
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal60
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

theorem original56_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → Bool)
    (read0 : ∀ j < 16, s.mem "vmul_17" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "vbitwise_not_1" j = Cell.mk .bool ((y j)))
    (enabled : y (off.val / 16) = Bool.true)
    : (Backward.Original56.evaluate rest 512 s).val.mem "vmul_18" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x (off.val % 16)) (fp32 1))) := by
  have inside := off.isLt
  simp only [Backward.Original56.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "vmul_18" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale, enabled, if_true]
  try rfl
  change Cell.mk .real (store32 (FP.mul .ieeeValue (x (off.val % 16)) (integerWord 1).f32)) = _
  rw [LiteralValues.one_word]

theorem original57_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 512, s.mem "vsigmoid_1" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "vadd_1" j = Cell.mk .real (store32 (y j)))
    : (Backward.Original57.evaluate rest 512 s).val.mem "vdiv_6" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (x off.val) (y (off.val / 16)))) := by
  have inside := off.isLt
  simp only [Backward.Original57.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "vdiv_6" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original58_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 512, s.mem "vdiv_6" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "vadd_1" j = Cell.mk .real (store32 (y j)))
    : (Backward.Original58.evaluate rest 512 s).val.mem "vdiv_7" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (x off.val) (y (off.val / 16)))) := by
  have inside := off.isLt
  simp only [Backward.Original58.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "vdiv_7" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original59_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32)
    (read0 : ∀ j < 512, s.mem "vmul_18" j = Cell.mk .real (store32 (x j)))
    : (Backward.Original59.evaluate rest 512 s).val.mem "vneg" off.val =
      Cell.mk .real (store32 ((x off.val).neg)) := by
  have inside := off.isLt
  simp only [Backward.Original59.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "vneg" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem original60_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 512, s.mem "vneg" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 512, s.mem "vdiv_7" j = Cell.mk .real (store32 (y j)))
    : (Backward.Original60.evaluate rest 512 s).val.mem "vmul_19" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x off.val) (y off.val))) := by
  have inside := off.isLt
  simp only [Backward.Original60.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "vmul_19" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

#axiomsClean original56_value
#axiomsClean original57_value
#axiomsClean original58_value
#axiomsClean original59_value
#axiomsClean original60_value

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues
