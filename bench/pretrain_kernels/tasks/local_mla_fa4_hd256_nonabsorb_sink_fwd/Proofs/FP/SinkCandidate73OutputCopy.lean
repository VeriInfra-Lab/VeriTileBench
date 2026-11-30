import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate73

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate73 (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 131072≤rows)
    (input : VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability.FirstRows s "candidate_vsoftmax_1" (fun j=>fp (firstProbability j))) :
    FirstHeadRows (runCandidate73 rest rows s).val "candidate_vto_copy_29" 8 (fun j=>bf (weight16 j)) := by
  intro g j
  let i := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have inside : i<rows := by unfold i; omega
  have group : i/16384%8=g.val := by unfold i; omega
  have row : i/128%128=0 := by unfold i; omega
  have key : i%128=j.val := by unfold i; omega
  change (runCandidate73 rest rows s).val.mem "candidate_vto_copy_29" i=_
  simp only [runCandidate73]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_29" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change Cell.mk .bf16 ((model rest).cast none .real .bf16
    ((s.mem "candidate_vsoftmax_1" (i/16384%8*16512+i/128%128*129+i%128)).read .real))=_
  rw [group,row,key,Nat.zero_mul,Nat.add_zero,input g j,read_fp]
  exact congrArg (Cell.mk .bf16) (FA4MLA.narrow32 (elementary rest) none (firstProbability j))

#axiomsClean stageWordsCandidate73

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
