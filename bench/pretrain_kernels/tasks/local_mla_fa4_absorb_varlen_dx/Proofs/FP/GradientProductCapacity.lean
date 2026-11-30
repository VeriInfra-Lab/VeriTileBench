import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductCapacity

open VeriTile Triton FP.Structural
open CandidateScoreWiden (Segment)
open GradientProducts

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 25000000

private abbrev limits := BufferBounds.bounds

structure Fits (seg : Segment) (p : Product) : Prop where
  left : 8 * leftSize seg p ≤ limits (GradientProducts.left seg p)
  right : 8 * rightSize seg p ≤ limits (GradientProducts.right seg p)
  output : 8 * area seg p ≤ limits (result seg p)

private theorem response_fits (seg : Segment) : Fits seg .response := by
  cases seg <;> constructor <;> decide +kernel

private theorem query_fits (seg : Segment) : Fits seg .query := by
  cases seg <;> constructor <;> decide +kernel

private theorem key_fits (seg : Segment) : Fits seg .key := by
  cases seg <;> constructor <;> decide +kernel

private theorem value_fits (seg : Segment) : Fits seg .value := by
  cases seg <;> constructor <;> decide +kernel

theorem fits (seg : Segment) (p : Product) : Fits seg p :=
  match p with
  | .response => response_fits seg
  | .query => query_fits seg
  | .key => key_fits seg
  | .value => value_fits seg

#axiomsClean response_fits
#axiomsClean query_fits
#axiomsClean key_fits
#axiomsClean value_fits
#axiomsClean fits

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientProductCapacity
