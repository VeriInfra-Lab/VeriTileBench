import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate53
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate54
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate55
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate56
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate57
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

abbrev candidateBF16_0 := FP.Value .bf16

theorem candidate53_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vsigmoid_1" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Candidate53.evaluate rest 512 s).val.mem "candidate_vdiv_2" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Candidate53.evaluate]
  rw [dense_at 512 "candidate_vdiv_2" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate54_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vdiv_2" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Candidate54.evaluate rest 512 s).val.mem "candidate_vdiv_3" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Candidate54.evaluate]
  rw [dense_at 512 "candidate_vdiv_3" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate55_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32)
    (read0 : s.mem "candidate_vmul_16" off.val = Cell.mk .real (store32 x)) :
    (Backward.Candidate55.evaluate rest 512 s).val.mem "candidate_vneg" off.val = Cell.mk .real (store32 (x.neg)) := by
  have inside := off.isLt
  simp only [Backward.Candidate55.evaluate]
  rw [dense_at 512 "candidate_vneg" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate56_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vneg" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vdiv_3" off.val = Cell.mk .real (store32 y)) :
    (Backward.Candidate56.evaluate rest 512 s).val.mem "candidate_vmul_17" off.val = Cell.mk .real (store32 (FP.mul .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Candidate56.evaluate]
  rw [dense_at 512 "candidate_vmul_17" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

theorem candidate57_at (rest : Algebra Word) (s : State Word) (off : Fin 512) (x : F32) (y : F32)
    (read0 : s.mem "candidate_vmul_16" off.val = Cell.mk .real (store32 x)) (read1 : s.mem "candidate_vadd_1" (off.val / 16) = Cell.mk .real (store32 y)) :
    (Backward.Candidate57.evaluate rest 512 s).val.mem "candidate_vdiv_4" off.val = Cell.mk .real (store32 (FP.div .ieeeValue x y)) := by
  have inside := off.isLt
  simp only [Backward.Candidate57.evaluate]
  rw [dense_at 512 "candidate_vdiv_4" _ _ _ inside]
  try dsimp only
  have row : off.val / 16 % 32 = off.val / 16 := Nat.mod_eq_of_lt (by omega)
  have flat : off.val / 16 * 16 + off.val % 16 = off.val := by omega
  simp only [row, flat, read0, read1, Cell.read_same,
    load_fp32, cast_real_identity, LiteralValues.one]
  try rfl

#axiomsClean candidate53_at
#axiomsClean candidate54_at
#axiomsClean candidate55_at
#axiomsClean candidate56_at
#axiomsClean candidate57_at

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.GradientPoints
