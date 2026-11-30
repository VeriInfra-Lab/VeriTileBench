import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate29

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 256)
    (in0 : MemoryAs s "candidate_vpow_2" 65536 (fun a => fp square32)) :
    MemoryAs (runCandidate29 rest rows s).val "candidate_vmean_1" rows (fun _ => fp square32) := by
  intro i inside
  simp only [runCandidate29]
  rw [PointwiseScratch.dense_at rows "candidate_vmean_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [(mapped_literals rest _).2.2.2.2.2.1]
  let row : Fin rows := ⟨i,inside⟩
  let xs : Values Word .real [rows,256] := fun t =>
    (s.mem "candidate_vpow_2" (t.1.val/128%2*32768+t.1.val%128*256+t.2.1.val)).read .real
  have values (lane : Fin 256) : xs (row,lane,PUnit.unit)=store32 square32 := by
    have hl := lane.isLt
    change (s.mem "candidate_vpow_2" (i/128%2*32768+i%128*256+lane.val)).read .real=_
    rw [in0 _ (by omega),read_fp]
  have sum : (model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)=store32 squareTotal := by
    change store32 ((List.finRange 256).foldl (fun a l =>
      FP.add .ieeeValue a (xs (row,l,PUnit.unit)).f32) zero32)=_
    simp only [values,store32,VeriTile.Triton.FP.ChunkedLM.fold_constant,List.length_finRange]
    exact congrArg store32 square_sum
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).binary (some .fp32) .real .div
      ((model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)) (store32 square32)))=_
  rw [sum]
  change fp (FP.div .ieeeValue squareTotal square32)=_
  exact congrArg fp upstream_values.2.2.2.2.2.2.2

#axiomsClean stageWordsCandidate29
end
end VeriTile.Triton.FP.NonAbsorbWideScore
