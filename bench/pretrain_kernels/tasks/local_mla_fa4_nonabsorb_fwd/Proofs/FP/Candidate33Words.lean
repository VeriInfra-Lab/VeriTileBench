import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate33

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536)
    (in0 : MemoryAs s "candidate_vto_copy_4" 256 (fun a => bf one16))
    (in1 : MemoryAs s "candidate_vmul_9" 65536 (fun a => fp one32)) :
    MemoryAs (runCandidate33 rest rows s).val "candidate_vmul_10" rows (fun _ => fp one32) := by
  intro i inside
  simp only [runCandidate33]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_10" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i%256<256 := by omega
  rw [in0 _ bound0,read_bf]
  have bound1 : i/32768%2*32768+i/256%128*256+i%256<65536 := by omega
  rw [in1 _ bound1,read_fp]
  have widen : (model rest).cast (some .fp32) .bf16 .real (store16 one16)=store32 one32 := by
    change store32 (FP.cast .fp32 .ieeeValue one16)=store32 one32
    exact congrArg store32 (show FP.cast .fp32 .ieeeValue one16=one32 by decide +kernel)
  rw [widen]
  change fp (FP.mul .ieeeValue one32 one32)=_
  rw [strict_zero.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate33
end
end VeriTile.Triton.FP.NonAbsorbWideScore
