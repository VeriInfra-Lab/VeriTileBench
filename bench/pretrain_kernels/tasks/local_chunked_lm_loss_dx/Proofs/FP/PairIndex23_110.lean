import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.GatherIndex
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original23
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate110

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair23_110 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i < 96) (inside : 192+i < rows) (localBound : i<cols)
    (laneEq : Corresponds s t "parameter1" "parameter1" 0 320)
    (dataEq : Corresponds s t "vneg_4" "candidate_vneg_18" (192*1024) (96*1024))
    (valid : 0 ≤ (s.mem "parameter1" (192+i)).read .int) :
    (runOriginal23 rest rows s).val.mem "vgather_1" (192+i) =
      (runCandidate110 rest cols t).val.mem "candidate_vgather_11" i := by
  simp only [runOriginal23,runCandidate110]
  rw [PointwiseScratch.dense_at rows "vgather_1" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vgather_11" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have matched : s.mem "parameter1" (192+i) = t.mem "parameter1" (192+i) := by
    simpa only [Nat.zero_add] using laneEq (192+i) (by omega)
  let label := (s.mem "parameter1" (192+i)).read .int
  have readLabel : (t.mem "parameter1" (192+i)).read .int = label := by rw [←matched]
  have labelBounds := gather_remainder label valid
  have same : s.mem "vneg_4" ((((192+i) : Nat): Int)*1024+label.tmod 1024).toNat =
      t.mem "candidate_vneg_18" (((i : Int)*1024+label.tmod 1024).toNat) := by
    rw [gather_offset _ _ valid,gather_offset _ _ valid]
    have address : (192+i)*1024+(label.tmod 1024).toNat=192*1024+
        (i*1024+(label.tmod 1024).toNat) := by omega
    rw [address]
    exact dataEq (i*1024+(label.tmod 1024).toNat) (by omega)
  try simp only [Nat.add_comm i 192]
  let result (c : Cell Word) : Cell Word := Cell.mk .real
    ((model rest).cast (some .fp32) .real .real ((model rest).fp32Load (c.read .real)))
  change result (s.mem "vneg_4" ((((192+i) : Nat): Int)*1024+
      sourceRemainder ((s.mem "parameter1" (192+i)).read .int)).toNat) =
    result (t.mem "candidate_vneg_18" (((i : Int)*1024+sourceRemainder ((t.mem "parameter1" (192+i)).read .int)).toNat))
  rw [readLabel, source_remainder_nonnegative _ valid]
  exact congrArg result same

#axiomsClean pair23_110
end
end VeriTile.Triton.FP.ChunkedLM.DX
