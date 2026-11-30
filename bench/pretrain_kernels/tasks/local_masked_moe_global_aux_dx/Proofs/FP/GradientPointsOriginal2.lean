import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal63
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal64
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal65
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal66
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

abbrev originalBF16_5 := FP.Value .bf16

theorem original63_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vdiv_8" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vsum_13" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Original63.evaluate rest 512 s).val.mem "vadd_3" off.val = Cell.mk .real (store32 (FP.add .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Original63.evaluate]
  rw [dense_at 512 "vadd_3" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original64_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "vadd_3" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "vsigmoid_1" off.val = Cell.mk .real (store32 y)) :
    (Backward.Original64.evaluate rest 512 s).val.mem "vsigmoid_backward" off.val = Cell.mk .real (store32 (FP.mul .ieeeValue (FP.mul .ieeeValue x y) (FP.sub .ieeeValue (fp32 1) y))) := by
  have inside := off.isLt
  simp only [Backward.Original64.evaluate]
  rw [dense_at 512 "vsigmoid_backward" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  change Cell.mk .real (store32 (FP.mul .ieeeValue (FP.mul .ieeeValue x y) (FP.sub .ieeeValue (integerWord 1).f32 y))) = _
  rw [LiteralValues.one_word]

theorem original65_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32)
    (read0 : s.mem "vsigmoid_backward" off.val = Cell.mk .real (store32 x)) :
    (Backward.Original65.evaluate rest 512 s).val.mem "vto_copy_6" off.val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue x)) := by
  have inside := off.isLt
  simp only [Backward.Original65.evaluate]
  rw [dense_at 512 "vto_copy_6" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem original66_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : originalBF16_5)
    (read0 : s.mem "vto_copy_6" off.val = Cell.mk .bf16 (store16 x)) :
    (Backward.Original66.evaluate rest 512 s).val.mem "out" off.val = Cell.mk .bf16 (store16 (x)) := by
  have inside := off.isLt
  simp only [Backward.Original66.evaluate]
  rw [dense_at 512 "out" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

#axiomsClean original63_at
#axiomsClean original64_at
#axiomsClean original65_at
#axiomsClean original66_at

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints
