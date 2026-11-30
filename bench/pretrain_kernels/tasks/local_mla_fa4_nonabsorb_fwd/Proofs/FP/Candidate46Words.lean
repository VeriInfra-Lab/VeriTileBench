import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate46

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate46 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 8192)
    (in0 : MemoryAs s "candidate_vmm_2" 81920 (fun a => bf (initialLatent (decide (a%320<256))))) :
    MemoryAs (runCandidate46 rest rows s).val "candidate_vmul_18" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate46]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_18" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have addr : i/4096%2*40960+i/32%128*320+i%32*2+256<81920 := by omega
  have unused : ¬ ((i/4096%2*40960+i/32%128*320+i%32*2+256)%320<256) := by omega
  rw [in0 _ addr,read_bf]
  have blank : decide ((i/4096%2*40960+i/32%128*320+i%32*2+256)%320<256)=Bool.false := decide_eq_false unused
  rw [blank]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue zero32))=_
  rw [strict_zero.2.2.2.2.2.2.1, strict_zero.2.2.2.2.2.2.2.2.2.2]

#axiomsClean stageWordsCandidate46
end
end VeriTile.Triton.FP.NonAbsorbWideScore
