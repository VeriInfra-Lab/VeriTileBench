import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage19
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage21
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem candidate_concat18 (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows)
    (fits : rows≤524288) :
    (runCandidate18 (tailRest rest) rows s).val.mem "candidate_vcat_1" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vadd" j.val).read .bf16) := by
  simp only [runCandidate18]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_1" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat]
  have bound := Nat.mod_lt j.val (by decide : 0<128)
  have index : j.val/4096%128*4096+j.val/2048%2*2048+j.val/128%16*128+j.val%128=j.val :=
    position_index j.val (j.isLt.trans_le fits)
  simp [bound,index]

theorem original_result21 (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows)
    (fits : rows≤524288) :
    (runOriginal21 (tailRest rest) rows s).val.mem "out" j.val =
      Cell.mk .bf16 ((s.mem "vcat_2" j.val).read .bf16) := by
  simp only [runOriginal21]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ j.isLt]
  have k : j.val/262144%2*262144+j.val/16384%16*16384+j.val/128%128*128+j.val%128=j.val :=
    input_index j.val (j.isLt.trans_le fits)
  rw [k]

theorem candidate_result20 (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows)
    (fits : rows≤524288) :
    (runCandidate20 (tailRest rest) rows s).val.mem "out" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vindex" j.val).read .bf16) := by
  simp only [runCandidate20]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ j.isLt]
  have k : j.val/262144%2*262144+j.val/16384%16*16384+j.val/128%128*128+j.val%128=j.val :=
    input_index j.val (j.isLt.trans_le fits)
  rw [k]

#axiomsClean candidate_concat18
#axiomsClean original_result21
#axiomsClean candidate_result20
end
end VeriTile.Triton.FP.RopeLayout.Interleave
