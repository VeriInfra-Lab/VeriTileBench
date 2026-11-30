import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate59
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate60
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate61
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate62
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

abbrev candidateBF16_5 := FP.Value .bf16

theorem candidate59_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vdiv_4" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vsum_13" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Candidate59.evaluate rest 512 s).val.mem "candidate_vadd_3" off.val = Cell.mk .real (store32 (FP.add .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Candidate59.evaluate]
  rw [dense_at 512 "candidate_vadd_3" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate60_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vadd_3" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vsigmoid_1" off.val = Cell.mk .real (store32 y)) :
    (Backward.Candidate60.evaluate rest 512 s).val.mem "candidate_vsigmoid_backward" off.val = Cell.mk .real (store32 (FP.mul .ieeeValue (FP.mul .ieeeValue x y) (FP.sub .ieeeValue (fp32 1) y))) := by
  have inside := off.isLt
  simp only [Backward.Candidate60.evaluate]
  rw [dense_at 512 "candidate_vsigmoid_backward" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  change Cell.mk .real (store32 (FP.mul .ieeeValue (FP.mul .ieeeValue x y) (FP.sub .ieeeValue (integerWord 1).f32 y))) = _
  rw [LiteralValues.one_word]

theorem candidate61_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32)
    (read0 : s.mem "candidate_vsigmoid_backward" off.val = Cell.mk .real (store32 x)) :
    (Backward.Candidate61.evaluate rest 512 s).val.mem "candidate_vto_copy_6" off.val = Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue x)) := by
  have inside := off.isLt
  simp only [Backward.Candidate61.evaluate]
  rw [dense_at 512 "candidate_vto_copy_6" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate62_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : candidateBF16_5)
    (read0 : s.mem "candidate_vto_copy_6" off.val = Cell.mk .bf16 (store16 x)) :
    (Backward.Candidate62.evaluate rest 512 s).val.mem "out" off.val = Cell.mk .bf16 (store16 (x)) := by
  have inside := off.isLt
  simp only [Backward.Candidate62.evaluate]
  rw [dense_at 512 "out" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

#axiomsClean candidate59_at
#axiomsClean candidate60_at
#axiomsClean candidate61_at
#axiomsClean candidate62_at

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints
