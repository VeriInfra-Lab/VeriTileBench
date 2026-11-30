import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal57
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal58
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal59
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal60
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal61
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.LiteralValues

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints
open VeriTile Triton FP.Structural FP.PointwiseScratch
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord load_fp32 cast_real_identity)
open CounterexampleWords (F32 fp32)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

abbrev originalBF16_0 := FP.Value .bf16

theorem original57_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vsigmoid_1" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Original57.evaluate rest 512 s).val.mem "vdiv_6" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Original57.evaluate]
  rw [dense_at 512 "vdiv_6" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original58_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vdiv_6" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Original58.evaluate rest 512 s).val.mem "vdiv_7" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Original58.evaluate]
  rw [dense_at 512 "vdiv_7" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original59_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32)
    (read0 : s.mem "vmul_18" off.val = Cell.mk .real (store32 x)) :
    (Backward.Original59.evaluate rest 512 s).val.mem "vneg" off.val = Cell.mk .real (store32 (x.neg)) := by
  have inside := off.isLt
  simp only [Backward.Original59.evaluate]
  rw [dense_at 512 "vneg" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original60_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vneg" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vdiv_7" off.val = Cell.mk .real (store32 y)) :
    (Backward.Original60.evaluate rest 512 s).val.mem "vmul_19" off.val = Cell.mk .real (store32 (FP.mul .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Original60.evaluate]
  rw [dense_at 512 "vmul_19" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original61_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vmul_18" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Original61.evaluate rest 512 s).val.mem "vdiv_8" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Original61.evaluate]
  rw [dense_at 512 "vdiv_8" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

#axiomsClean original57_at
#axiomsClean original58_at
#axiomsClean original59_at
#axiomsClean original60_at
#axiomsClean original61_at

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints
