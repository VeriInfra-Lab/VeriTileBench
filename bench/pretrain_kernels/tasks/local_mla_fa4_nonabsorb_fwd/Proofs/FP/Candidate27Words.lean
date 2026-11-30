import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate27

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_2" 81920 (fun a => bf (initialLatent (decide (a%320<256))))) :
    MemoryAs (runCandidate27 rest rows s).val "candidate_vto_copy_18" rows (fun _ => fp sixteen32) := by
  intro i inside
  simp only [runCandidate27]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_18" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*40960+i/256%128*320+i%256<81920 := by omega
  rw [in0 _ bound0,read_bf]
  have lane : (i/32768%2*40960+i/256%128*320+i%256)%320<256 := by omega
  simp only [lane,decide_true,initialLatent,if_true]
  change fp (FP.cast .fp32 .ieeeValue sixteen16)=_
  rw [upstream_values.2.1]

#axiomsClean stageWordsCandidate27
end
end VeriTile.Triton.FP.NonAbsorbWideScore
