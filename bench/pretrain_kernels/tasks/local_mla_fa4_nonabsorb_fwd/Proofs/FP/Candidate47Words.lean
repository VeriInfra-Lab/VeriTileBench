import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate47

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate47 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s "candidate_vmul_17" 8192 (fun a => bf plus16))
    (in1 : MemoryAs s "candidate_vmul_18" 8192 (fun a => bf plus16)) :
    MemoryAs (runCandidate47 rest rows s).val "candidate_vadd_5" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate47]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_5" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*4096+i/32%128*32+i%32<8192 := by omega
  rw [in0 _ addr,read_bf,in1 _ addr,read_bf]
  change bf (FP.add .ieeeValue plus16 plus16)=_
  rw [strict_zero.2.2.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate47
end
end VeriTile.Triton.FP.NonAbsorbWideScore
