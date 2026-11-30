import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate75
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OutputHeads

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 2048≤rows)
    (input : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16)) :
    MemoryAs (runCandidate75 rest rows s).val "candidate_vcat_6" 2048 (fun _=>bf plus16) := by
  intro i inside
  have j : i%256<256 := Nat.mod_lt _ (by decide)
  have g : i/256<8 := by omega
  have idx : (i/256%8*32768+i/2048%256*256+i%256)/32768%8=i/256 := by omega
  have localRow : i / 2048 % 128 = 0 := by omega
  simp only [runCandidate75]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_6" _ _ i (by omega)]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have accept : i/2048%256<128 := by omega
  rw [if_pos accept,idx,localRow,Nat.zero_mul,Nat.add_zero]
  have cell := input ⟨i/256,g⟩ ⟨i%256,j⟩
  change s.mem "candidate_vbmm_3" (i/256*32768+i%256)=bf plus16 at cell
  rw [cell,read_bf]
  rfl

#axiomsClean stageWordsCandidate75

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
