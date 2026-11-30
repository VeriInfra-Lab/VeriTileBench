import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.GatherIndex
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original27
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate75

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair27_75 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i < 96) (inside : 96+i < rows) (localBound : i<cols)
    (laneEq : Corresponds s t "vmax_1_index" "candidate_vmax_6_index" 96 96)
    (dataEq : Corresponds s t "vscatter" "candidate_vscatter_2" (96*1024) (96*1024))
    (valid : 0 ≤ (s.mem "vmax_1_index" (96+i)).read .int) :
    (runOriginal27 rest rows s).val.mem "vgather_2" (96+i) =
      (runCandidate75 rest cols t).val.mem "candidate_vgather_9" i := by
  simp only [runOriginal27,runCandidate75]
  rw [PointwiseScratch.dense_at rows "vgather_2" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vgather_9" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have matched : s.mem "vmax_1_index" (96+i) = t.mem "candidate_vmax_6_index" (i) := by
    simpa only [Nat.zero_add] using laneEq (i) (by omega)
  let label := (s.mem "vmax_1_index" (96+i)).read .int
  have readLabel : (t.mem "candidate_vmax_6_index" (i)).read .int = label := by rw [←matched]
  have labelBounds := gather_remainder label valid
  have same : s.mem "vscatter" ((((96+i) : Nat): Int)*1024+label.tmod 1024).toNat =
      t.mem "candidate_vscatter_2" (((i : Int)*1024+label.tmod 1024).toNat) := by
    rw [gather_offset _ _ valid,gather_offset _ _ valid]
    have address : (96+i)*1024+(label.tmod 1024).toNat=96*1024+
        (i*1024+(label.tmod 1024).toNat) := by omega
    rw [address]
    exact dataEq (i*1024+(label.tmod 1024).toNat) (by omega)

  let result (c : Cell Word) : Cell Word := Cell.mk .real
    ((model rest).cast (some .fp32) .real .real ((model rest).fp32Load (c.read .real)))
  change result (s.mem "vscatter" ((((96+i) : Nat): Int)*1024+
      sourceRemainder ((s.mem "vmax_1_index" (96+i)).read .int)).toNat) =
    result (t.mem "candidate_vscatter_2" (((i : Int)*1024+sourceRemainder ((t.mem "candidate_vmax_6_index" (i)).read .int)).toNat))
  rw [readLabel, source_remainder_nonnegative _ valid]
  exact congrArg result same

#axiomsClean pair27_75
end
end VeriTile.Triton.FP.ChunkedLM.DX
