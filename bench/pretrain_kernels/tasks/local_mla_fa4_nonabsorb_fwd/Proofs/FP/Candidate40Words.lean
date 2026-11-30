import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate40

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmul_13" 65536 (fun a => bf plus16))
    (in1 : MemoryAs s "candidate_vmul_14" 65536 (fun a => bf plus16)) :
    MemoryAs (runCandidate40 rest rows s).val "candidate_vadd_4" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate40]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_4" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*32768+i/4096%8*4096+i/32%128*32+i%32<65536 := by omega
  rw [in0 _ addr,read_bf,in1 _ addr,read_bf]
  change bf (FP.add .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate40
end
end VeriTile.Triton.FP.NonAbsorbWideScore
