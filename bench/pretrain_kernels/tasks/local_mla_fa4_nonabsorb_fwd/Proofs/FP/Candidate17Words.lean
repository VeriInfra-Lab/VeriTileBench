import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate17

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm" 65536 (fun a => bf sixteen16)) :
    MemoryAs (runCandidate17 rest rows s).val "candidate_vto_copy_16" rows (fun _ => fp sixteen32) := by
  intro i inside
  simp only [runCandidate17]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_16" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in0 _ bound0,read_bf]
  change fp (FP.cast .fp32 .ieeeValue sixteen16)=_
  rw [upstream_values.2.1]

#axiomsClean stageWordsCandidate17
end
end VeriTile.Triton.FP.NonAbsorbWideScore
