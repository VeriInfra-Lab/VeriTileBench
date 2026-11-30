import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate75

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 1024≤rows)
    (input : FirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16)) :
    MemoryAs (runCandidate75 rest rows s).val "candidate_vcat_4" 1024 (fun _=>bf plus16) := by
  intro i inside
  have j : i%128<128 := Nat.mod_lt _ (by decide)
  have g : i/128<8 := by omega
  have row : i/1024%256=0 := by omega
  have idx : (i/128%8*16384+i/1024%256*128+i%128)/16384%8=i/128 := by omega
  have localRow : i/1024%128=0 := by omega
  simp only [runCandidate75]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_4" _ _ i (by omega)]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have accept : i/1024%256<128 := by omega
  rw [if_pos accept,idx,localRow,Nat.zero_mul,Nat.add_zero]
  have cell := input ⟨i/128,g⟩ ⟨i%128,j⟩
  change s.mem "candidate_vbmm_3" (i/128*16384+i%128)=bf plus16 at cell
  rw [cell,read_bf]
  rfl

#axiomsClean stageWordsCandidate75

end
end VeriTile.Triton.FP.NonAbsorbWideScore
