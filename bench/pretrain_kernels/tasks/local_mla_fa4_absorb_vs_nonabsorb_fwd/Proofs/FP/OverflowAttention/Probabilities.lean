import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OverflowRow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity nan32 softmaxValue)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (overflowLogit a)))
    (g : Fin 8) (j : Fin 128) (inside : g.val*16384+j.val<rows) :
    (runCandidate61 (witnessRest rest) rows s).val.mem "candidate_vsoftmax" (g.val*16384+j.val)=fp (overflowProbability j) := by
  let index := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have group : index/16384%8=g.val := by unfold index; omega
  have q : index/128%128=0 := by unfold index; omega
  have k : index%128=j.val := by unfold index; omega
  change (runCandidate61 (witnessRest rest) rows s).val.mem "candidate_vsoftmax" index=_
  simp only [runCandidate61]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ index inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load ]
  let row : Fin rows := ⟨index,inside⟩
  let src : Values Word .real [rows,128] :=
    fun t => (s.mem "candidate_vmasked_fill_2" (t.1.val/16384%8*16384+t.1.val/128%128*128+t.2.1.val%128)).read .real
  have firstRow (l : Fin 128) : overflowLogit (g.val * 16384 + l.val) = overflowLogit l.val := by
    have fit := l.isLt
    unfold overflowLogit causalOff
    rw [show (g.val * 16384 + l.val) / 128 % 128 = l.val / 128 % 128 by omega,
      show (g.val * 16384 + l.val) % 128 = l.val % 128 by omega]
  have reads (l : Fin 128) : src (row,l,PUnit.unit)=store32 (overflowLogit l.val) := by
    change (s.mem "candidate_vmasked_fill_2" (index/16384%8*16384+index/128%128*128+l.val%128)).read .real=_
    have lb := l.isLt
    rw [group,q,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt lb,input _ (by omega),read_fp,firstRow]
  have same : ∀ (i : Fin 128), (s.mem "candidate_vmasked_fill_2" (g.val*16384+i.val)).read .real=store32 (overflowLogit i.val) := by
    intro i
    have ib := i.isLt
    rw [input _ (by omega),read_fp,firstRow]
  have selected : softmaxValue (elementary (witnessRest rest)) src row
       ((s.mem "candidate_vmasked_fill_2" (g.val*16384+j.val)).read .real)=store32 (overflowProbability j) := by
    rw [same j]
    exact local_mla_fa4_te_rope_absorb_fwd.OverflowRow.softmax_row
      rest src row (fun p => overflowLogit p.val) j reads (by decide +kernel)
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill_2" (index/16384%8*16384+index/128%128*128+index%128)).read .real))=_
  rw [group,q,k,Nat.zero_mul,Nat.add_zero,selected]
  rfl

#axiomsClean stageWordsCandidate61
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate62 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 131072≤rows)
    (input : FirstHeadRows s "candidate_vsoftmax" 8 (fun j=>fp (overflowProbability j))) :
    FirstHeadRows (runCandidate62 rest rows s).val "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j)) := by
  intro g j
  let i := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have inside : i<rows := by unfold i; omega
  have group : i/16384%8=g.val := by unfold i; omega
  have row : i/128%128=0 := by unfold i; omega
  have key : i%128=j.val := by unfold i; omega
  change (runCandidate62 rest rows s).val.mem "candidate_vto_copy_22" i=_
  simp only [runCandidate62]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_22" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change Cell.mk .bf16 ((model rest).cast none .real .bf16
    ((s.mem "candidate_vsoftmax" (i/16384%8*16384+i/128%128*128+i%128)).read .real))=_
  rw [group,row,key,Nat.zero_mul,Nat.add_zero,input g j,read_fp]
  simpa only [overflowWeight, overflowProbability, nan16] using
    congrArg (Cell.mk .bf16) (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary rest) none nan32)

#axiomsClean stageWordsCandidate62

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity nan32 softmaxValue)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate72 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (overflowLogit a)))
    (g : Fin 8) (j : Fin 128) (inside : g.val*16384+j.val<rows) :
    (runCandidate72 (witnessRest rest) rows s).val.mem "candidate_vsoftmax_1" (g.val*16384+j.val)=fp (overflowProbability j) := by
  let index := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have group : index/16384%8=g.val := by unfold index; omega
  have q : index/128%128=0 := by unfold index; omega
  have k : index%128=j.val := by unfold index; omega
  change (runCandidate72 (witnessRest rest) rows s).val.mem "candidate_vsoftmax_1" index=_
  simp only [runCandidate72]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ index inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load ]
  let row : Fin rows := ⟨index,inside⟩
  let src : Values Word .real [rows,128] :=
    fun t => (s.mem "candidate_vmasked_fill_3" (t.1.val/16384%8*16384+t.1.val/128%128*128+t.2.1.val%128)).read .real
  have firstRow (l : Fin 128) : overflowLogit (g.val * 16384 + l.val) = overflowLogit l.val := by
    have fit := l.isLt
    unfold overflowLogit causalOff
    rw [show (g.val * 16384 + l.val) / 128 % 128 = l.val / 128 % 128 by omega,
      show (g.val * 16384 + l.val) % 128 = l.val % 128 by omega]
  have reads (l : Fin 128) : src (row,l,PUnit.unit)=store32 (overflowLogit l.val) := by
    change (s.mem "candidate_vmasked_fill_3" (index/16384%8*16384+index/128%128*128+l.val%128)).read .real=_
    have lb := l.isLt
    rw [group,q,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt lb,input _ (by omega),read_fp,firstRow]
  have same : ∀ (i : Fin 128), (s.mem "candidate_vmasked_fill_3" (g.val*16384+i.val)).read .real=store32 (overflowLogit i.val) := by
    intro i
    have ib := i.isLt
    rw [input _ (by omega),read_fp,firstRow]
  have selected : softmaxValue (elementary (witnessRest rest)) src row
       ((s.mem "candidate_vmasked_fill_3" (g.val*16384+j.val)).read .real)=store32 (overflowProbability j) := by
    rw [same j]
    exact local_mla_fa4_te_rope_absorb_fwd.OverflowRow.softmax_row
      rest src row (fun p => overflowLogit p.val) j reads (by decide +kernel)
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill_3" (index/16384%8*16384+index/128%128*128+index%128)).read .real))=_
  rw [group,q,k,Nat.zero_mul,Nat.add_zero,selected]
  rfl

#axiomsClean stageWordsCandidate72
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate73 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 131072≤rows)
    (input : FirstHeadRows s "candidate_vsoftmax_1" 8 (fun j=>fp (overflowProbability j))) :
    FirstHeadRows (runCandidate73 rest rows s).val "candidate_vto_copy_25" 8 (fun j=>bf (overflowWeight j)) := by
  intro g j
  let i := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have inside : i<rows := by unfold i; omega
  have group : i/16384%8=g.val := by unfold i; omega
  have row : i/128%128=0 := by unfold i; omega
  have key : i%128=j.val := by unfold i; omega
  change (runCandidate73 rest rows s).val.mem "candidate_vto_copy_25" i=_
  simp only [runCandidate73]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_25" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change Cell.mk .bf16 ((model rest).cast none .real .bf16
    ((s.mem "candidate_vsoftmax_1" (i/16384%8*16384+i/128%128*128+i%128)).read .real))=_
  rw [group,row,key,Nat.zero_mul,Nat.add_zero,input g j,read_fp]
  simpa only [overflowWeight, overflowProbability, nan16] using
    congrArg (Cell.mk .bf16) (VeriTile.Triton.FP.FA4MLA.narrow32 (elementary rest) none nan32)

#axiomsClean stageWordsCandidate73

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
