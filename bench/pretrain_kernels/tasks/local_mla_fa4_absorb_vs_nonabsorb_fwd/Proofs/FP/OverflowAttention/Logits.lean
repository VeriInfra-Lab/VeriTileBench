import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate56
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate60
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate67
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate71
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp positiveInfinity)) :
    MemoryAs (runCandidate56 rest rows s).val "candidate_vmul_19" rows (fun a=>fp positiveInfinity) := by
  intro i inside
  simp only [runCandidate56]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmul_19" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have index : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  rw [in0 _ index,read_fp,(mapped_literals rest _).2.2.2.2.2.2.2.1]
  exact congrArg fp (by decide +kernel :
    FP.mul .ieeeValue positiveInfinity scoreScale = positiveInfinity)

#axiomsClean stageWordsCandidate56
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (in1 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity)) :
    MemoryAs (runCandidate60 rest rows s).val "candidate_vmasked_fill_2" rows (fun a=>fp (overflowLogit a)) := by
  intro i inside
  simp only [runCandidate60]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmasked_fill_2" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have x : i/128%128*128+i%128<16384 := by omega
  have y : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  simp only [in0 _ x,read_predicate,causal_wrap,in1 _ y,read_fp]
  unfold overflowLogit
  cases causalOff i <;> rfl

#axiomsClean stageWordsCandidate60
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vbmm_4" 131072 (fun a=>fp positiveInfinity)) :
    MemoryAs (runCandidate67 rest rows s).val "candidate_vmul_20" rows (fun a=>fp positiveInfinity) := by
  intro i inside
  simp only [runCandidate67]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmul_20" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have index : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  rw [in0 _ index,read_fp,(mapped_literals rest _).2.2.2.2.2.2.2.1]
  exact congrArg fp (by decide +kernel :
    FP.mul .ieeeValue positiveInfinity scoreScale = positiveInfinity)

#axiomsClean stageWordsCandidate67
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate71 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (in1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity)) :
    MemoryAs (runCandidate71 rest rows s).val "candidate_vmasked_fill_3" rows (fun a=>fp (overflowLogit a)) := by
  intro i inside
  simp only [runCandidate71]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmasked_fill_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have x : i/128%128*128+i%128<16384 := by omega
  have y : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  simp only [in0 _ x,read_predicate,causal_wrap,in1 _ y,read_fp]
  unfold overflowLogit
  cases causalOff i <;> rfl

#axiomsClean stageWordsCandidate71
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
