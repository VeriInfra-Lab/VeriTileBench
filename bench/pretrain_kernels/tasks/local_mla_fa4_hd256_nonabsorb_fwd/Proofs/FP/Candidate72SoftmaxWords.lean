import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore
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
    (input : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalHDWord a)))
    (g : Fin 8) (j : Fin 128) (inside : g.val*16384+j.val<rows) :
    (runCandidate72 (witnessRest rest) rows s).val.mem "candidate_vsoftmax_1" (g.val*16384+j.val)=fp (firstProbability j) := by
  let index := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have group : index/16384%8=g.val := by unfold index; omega
  have q : index/128%128=0 := by unfold index; omega
  have k : index%128=j.val := by unfold index; omega
  change (runCandidate72 (witnessRest rest) rows s).val.mem "candidate_vsoftmax_1" index=_
  simp only [runCandidate72]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ index inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load ]
  let row : Fin rows := ⟨index,inside⟩
  let src : Values Word .real [rows,128] :=
    fun t => (s.mem "candidate_vmasked_fill_3" (t.1.val/16384%8*16384+t.1.val/128%128*128+t.2.1.val%128)).read .real
  have reads (l : Fin 128) : src (row,l,PUnit.unit)=store32 (wideHDFirstRow l) := by
    change (s.mem "candidate_vmasked_fill_3" (index/16384%8*16384+index/128%128*128+l.val%128)).read .real=_
    have lb := l.isLt
    rw [group,q,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt lb,input _ (by omega),read_fp,hd_first_row_logits]
  have same : ∀ (i : Fin 128), (s.mem "candidate_vmasked_fill_3" (g.val*16384+i.val)).read .real=store32 (wideHDFirstRow i) := by
    intro i
    have ib := i.isLt
    rw [input _ (by omega),read_fp,hd_first_row_logits]
  -- The source matrix's addresses remain in src. Only this observed row is replaced.
  have selected : softmaxValue (elementary (witnessRest rest)) src row
       ((s.mem "candidate_vmasked_fill_3" (g.val*16384+j.val)).read .real)=store32 (firstProbability j) := by
    rw [same j,hd_probability rest src row j reads]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill_3" (index/16384%8*16384+index/128%128*128+index%128)).read .real))=_
  rw [group,q,k,Nat.zero_mul,Nat.add_zero,selected]
  rfl

#axiomsClean stageWordsCandidate72
end
end VeriTile.Triton.FP.HD256NonAbsorbScore
