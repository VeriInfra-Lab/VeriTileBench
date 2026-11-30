import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate65

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤196608)
    (source : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    MemoryAs (runCandidate65 rest rows s).val "candidate_vto_copy_24" rows
      (fun a=>fp (headLane32 Bool.false (decide (a%192=0)))) := by
  intro i inside
  simp only [runCandidate65]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have address : i/192%128*1536+i/24576%8*192+i%192+196608<393216 := by omega
  have lane : (i/192%128*1536+i/24576%8*192+i%192+196608)%192=i%192 := by omega
  rw [source _ address,read_bf,lane]
  rfl

#axiomsClean stageWordsCandidate65
end
end VeriTile.Triton.FP.NonAbsorbWideScore
