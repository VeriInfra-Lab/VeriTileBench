import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original6

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem chosen_index (rest : Algebra Word) (rows : Nat) (s : State Word)
    (i : Nat) (inside : i<rows) :
    0 ≤ ((runOriginal6 rest rows s).val.mem "vmax_1_index" i).read .int := by
  simp only [runOriginal6]
  rw [PointwiseScratch.dense_at rows "vmax_1_index" _ _ _ inside]
  change 0 ≤ Int.ofNat (best (by decide : 0<1024) (fun k =>
    ((s.mem "vto_copy_1" (i*1024+k.val%1024)).read .real).f32)).val
  exact Int.natCast_nonneg _

def sourceRemainder (v : Int) : Int :=
  v - (if v < 0 then -(1024 * (-v / 1024)) else 1024 * (v / 1024))

theorem source_remainder_nonnegative (v : Int) (valid : 0 ≤ v) :
    sourceRemainder v = v.tmod 1024 := by
  unfold sourceRemainder
  rw [if_neg (by omega), Int.tmod_def, Int.tdiv_eq_ediv_of_nonneg valid]

theorem gather_nonnegative (v : Int) (valid : 0 ≤ v) : 0 ≤ v.tmod 1024 :=
  Int.tmod_nonneg _ valid

theorem gather_remainder (v : Int) (valid : 0 ≤ v) : (v.tmod 1024).toNat < 1024 := by
  have low := gather_nonnegative v valid
  have high := Int.tmod_lt_of_pos v (show (0:Int)<1024 by decide)
  omega

theorem gather_offset (row : Nat) (v : Int) (valid : 0 ≤ v) :
    ((row : Int)*1024+v.tmod 1024).toNat=row*1024+(v.tmod 1024).toNat := by
  rw [Int.toNat_add (by omega) (gather_nonnegative v valid)]
  omega

#axiomsClean chosen_index
#axiomsClean source_remainder_nonnegative
#axiomsClean gather_nonnegative
#axiomsClean gather_remainder
#axiomsClean gather_offset
end
end VeriTile.Triton.FP.ChunkedLM.DX
