import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original58

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity nan32 softmaxValue)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤262144) (input : MemoryAs s "vto_copy_20" 262144 (fun _=>fp positiveInfinity)) :
    MemoryAs (runOriginal58 (witnessRest rest) rows s).val "vsoftmax" rows (fun _=>fp nan32) := by
  intro i inside
  simp only [runOriginal58]
  rw [PointwiseScratch.dense_at rows "vsoftmax" _ _ i inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load]
  let row : Fin rows := ⟨i,inside⟩
  let chosen : Fin 128 := ⟨i%128,Nat.mod_lt _ (by decide)⟩
  let src : Values Word .real [rows,128] :=
    fun t => (s.mem "vto_copy_20"
      (t.1.val/131072%2*131072+t.1.val/16384%8*16384+t.1.val/128%128*128+t.2.1.val%128)).read .real
  have reads (l : Fin 128) : src (row,l,PUnit.unit)=store32 positiveInfinity := by
    have bounded := l.isLt
    change (s.mem "vto_copy_20" (i/131072%2*131072+i/16384%8*16384+i/128%128*128+l.val%128)).read .real=_
    rw [input _ (by omega),read_fp]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "vto_copy_20" (i/131072%2*131072+i/16384%8*16384+i/128%128*128+i%128)).read .real))=_
  rw [input _ (by omega),read_fp,old_probability rest src row chosen reads]
  rfl

#axiomsClean stageWordsOriginal58
end
end VeriTile.Triton.FP.NonAbsorbWideScore
