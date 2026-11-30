import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate36

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vmm_1" 393216 (fun a => bf (headLane Bool.true (decide (a%192=0))))) :
    MemoryAs (runCandidate36 rest rows s).val "candidate_vmul_12" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate36]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_12" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129<393216 := by omega
  have unused : ¬ ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/32768%2*196608+i/32%128*1536+i/4096%8*192+i%32*2+129)%192=0)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean stageWordsCandidate36
end
end VeriTile.Triton.FP.NonAbsorbWideScore
