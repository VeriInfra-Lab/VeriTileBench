import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate51
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate52
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate53
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate54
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

theorem candidate50_value (rest : Algebra Word) (s : State Word) (off : Fin 1)
    (x : Nat → F32)
    (read0 : ∀ j < 1, s.mem "candidate_vmul_12" j = Cell.mk .real (store32 (x j)))
    : (Backward.Candidate50.evaluate rest 1 s).val.mem "candidate_vmul_14" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (fp32 1) (x 0))) := by
  have inside := off.isLt
  simp only [Backward.Candidate50.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 1 "candidate_vmul_14" _ _ _ inside]
  try dsimp only
  have zero : off.val = 0 := by omega
  simp (disch := omega) only [zero, read0, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl
  change Cell.mk .real (store32 (FP.mul .ieeeValue (integerWord 1).f32 (x 0))) = _
  rw [LiteralValues.one_word]

theorem candidate51_value (rest : Algebra Word) (s : State Word) (off : Fin 16)
    (x : Nat → F32) (y : Nat → Int)
    (read0 : ∀ j < 1, s.mem "candidate_vmul_14" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 16, s.mem "candidate_vadd_2" j = Cell.mk .int ((y j)))
    : (Backward.Candidate51.evaluate rest 16 s).val.mem "candidate_vmul_15" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x 0) (integerWord (y off.val)).f32)) := by
  have inside := off.isLt
  simp only [Backward.Candidate51.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 16 "candidate_vmul_15" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem candidate52_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → Bool)
    (read0 : ∀ j < 16, s.mem "candidate_vmul_15" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "candidate_vbitwise_not_1" j = Cell.mk .bool ((y j)))
    (enabled : y (off.val / 16) = Bool.true)
    : (Backward.Candidate52.evaluate rest 512 s).val.mem "candidate_vmul_16" off.val =
      Cell.mk .real (store32 (FP.mul .ieeeValue (x (off.val % 16)) (fp32 1))) := by
  have inside := off.isLt
  simp only [Backward.Candidate52.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "candidate_vmul_16" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale, enabled, if_true]
  try rfl
  change Cell.mk .real (store32 (FP.mul .ieeeValue (x (off.val % 16)) (integerWord 1).f32)) = _
  rw [LiteralValues.one_word]

theorem candidate53_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 512, s.mem "candidate_vsigmoid_1" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "candidate_vadd_1" j = Cell.mk .real (store32 (y j)))
    : (Backward.Candidate53.evaluate rest 512 s).val.mem "candidate_vdiv_2" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (x off.val) (y (off.val / 16)))) := by
  have inside := off.isLt
  simp only [Backward.Candidate53.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "candidate_vdiv_2" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

theorem candidate54_value (rest : Algebra Word) (s : State Word) (off : Fin 512)
    (x : Nat → F32) (y : Nat → F32)
    (read0 : ∀ j < 512, s.mem "candidate_vdiv_2" j = Cell.mk .real (store32 (x j)))
    (read1 : ∀ j < 32, s.mem "candidate_vadd_1" j = Cell.mk .real (store32 (y j)))
    : (Backward.Candidate54.evaluate rest 512 s).val.mem "candidate_vdiv_3" off.val =
      Cell.mk .real (store32 (FP.div .ieeeValue (x off.val) (y (off.val / 16)))) := by
  have inside := off.isLt
  simp only [Backward.Candidate54.evaluate]
  try rw [singleton_scatter_zero]
  rw [dense_at 512 "candidate_vdiv_3" _ _ _ inside]
  try dsimp only
  have flat : off.val / 16 % 32 * 16 + off.val % 16 = off.val := by omega
  have row : off.val / 16 % 32 = off.val / 16 := by
    exact Nat.mod_eq_of_lt (by omega)
  have flatPlain : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp (disch := omega) only [flat, row, flatPlain, read0, read1, Cell.read_same, cast_real_identity, load_fp32, LiteralValues.one, LiteralValues.scale]
  try rfl

#axiomsClean candidate50_value
#axiomsClean candidate51_value
#axiomsClean candidate52_value
#axiomsClean candidate53_value
#axiomsClean candidate54_value

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.BackwardValues
