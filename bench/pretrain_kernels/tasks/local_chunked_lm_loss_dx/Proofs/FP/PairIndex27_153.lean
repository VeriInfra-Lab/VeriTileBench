import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.GatherIndex
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original27
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate153

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair27_153 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i < 32) (inside : 288+i < rows) (localBound : i<cols)
    (laneEq : Corresponds s t "vmax_1_index" "candidate_vmax_8_index" 288 32)
    (dataEq : Corresponds s t "vscatter" "candidate_vscatter_6" (288*1024) (32*1024))
    (valid : 0 ≤ (s.mem "vmax_1_index" (288+i)).read .int) :
    (runOriginal27 rest rows s).val.mem "vgather_2" (288+i) =
      (runCandidate153 rest cols t).val.mem "candidate_vgather_15" i := by
  simp only [runOriginal27,runCandidate153]
  rw [PointwiseScratch.dense_at rows "vgather_2" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vgather_15" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have matched : s.mem "vmax_1_index" (288+i) = t.mem "candidate_vmax_8_index" (i) := by
    simpa only [Nat.zero_add] using laneEq (i) (by omega)
  let label := (s.mem "vmax_1_index" (288+i)).read .int
  have readLabel : (t.mem "candidate_vmax_8_index" (i)).read .int = label := by rw [←matched]
  have labelBounds := gather_remainder label valid
  have same : s.mem "vscatter" ((((288+i) : Nat): Int)*1024+label.tmod 1024).toNat =
      t.mem "candidate_vscatter_6" (((i : Int)*1024+label.tmod 1024).toNat) := by
    rw [gather_offset _ _ valid,gather_offset _ _ valid]
    have address : (288+i)*1024+(label.tmod 1024).toNat=288*1024+
        (i*1024+(label.tmod 1024).toNat) := by omega
    rw [address]
    exact dataEq (i*1024+(label.tmod 1024).toNat) (by omega)

  let result (c : Cell Word) : Cell Word := Cell.mk .real
    ((model rest).cast (some .fp32) .real .real ((model rest).fp32Load (c.read .real)))
  change result (s.mem "vscatter" ((((288+i) : Nat): Int)*1024+
      sourceRemainder ((s.mem "vmax_1_index" (288+i)).read .int)).toNat) =
    result (t.mem "candidate_vscatter_6" (((i : Int)*1024+sourceRemainder ((t.mem "candidate_vmax_8_index" (i)).read .int)).toNat))
  rw [readLabel, source_remainder_nonnegative _ valid]
  exact congrArg result same

#axiomsClean pair27_153
end
end VeriTile.Triton.FP.ChunkedLM.DX
