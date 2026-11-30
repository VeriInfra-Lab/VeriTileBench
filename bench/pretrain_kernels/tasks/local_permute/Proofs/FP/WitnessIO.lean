import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.IO

namespace VeriTile.Bench.PretrainKernels.local_permute
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

namespace FPWitness

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))
  · exact fun _=>negativeInput
  · exact fun _=>store32 (FP.Value.zero .fp32)

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i <;> rfl

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Word).buffers then
    if r ∈ (["candidate_vtopk_value", "candidate_vtopk_index", "candidate_vremainder"] : List RegionName) then 256 else
    if r ∈ (["parameter0", "candidate_vscatter", "candidate_vsort_value", "candidate_vsort_index"] : List RegionName) then 32768 else
    if r ∈ (["input0", "vto_copy_1", "candidate_vto_copy_1", "candidate_vindex_select", "candidate_vscatter_add", "out"] : List RegionName) then 524288 else
    0
  else 0

theorem input_bound (i : Fin (IO.FP.io Word).inputs.length)
    (j : TileIndex ((IO.FP.io Word).inputs[i]).shape) :
    (IO.FP.io Word).read i vals j < bounds (IO.FP.io Word).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [524288] j < bounds "input0"
    have supported : 524288≤bounds "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "parameter0"
    have supported : 32768≤bounds "parameter0" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem output_bound (o : Fin (IO.FP.io Word).outputs.length)
    (j : TileIndex ((IO.FP.io Word).outputs[o]).shape) :
    (IO.FP.io Word).write o vals j < bounds (IO.FP.io Word).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [524288] j < bounds "out"
    have supported : 524288≤bounds "out" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem scratch_bound (k : Fin (IO.FP.io Word).scratch.length)
    (j : TileIndex ((IO.FP.io Word).scratch[k]).shape) :
    (IO.FP.io Word).scratchWrite k vals j < bounds (IO.FP.io Word).scratch[k].buf := by
  fin_cases k
  · change TileShape.linearIndex [524288] j < bounds "vto_copy_1"
    have supported : 524288≤bounds "vto_copy_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [256] j < bounds "candidate_vtopk_value"
    have supported : 256≤bounds "candidate_vtopk_value" := by decide +kernel
    exact (show TileShape.linearIndex [256] j<256 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [256] j < bounds "candidate_vtopk_index"
    have supported : 256≤bounds "candidate_vtopk_index" := by decide +kernel
    exact (show TileShape.linearIndex [256] j<256 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vscatter"
    have supported : 32768≤bounds "candidate_vscatter" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [524288] j < bounds "candidate_vto_copy_1"
    have supported : 524288≤bounds "candidate_vto_copy_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vsort_value"
    have supported : 32768≤bounds "candidate_vsort_value" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vsort_index"
    have supported : 32768≤bounds "candidate_vsort_index" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [256] j < bounds "candidate_vremainder"
    have supported : 256≤bounds "candidate_vremainder" := by decide +kernel
    exact (show TileShape.linearIndex [256] j<256 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [524288] j < bounds "candidate_vindex_select"
    have supported : 524288≤bounds "candidate_vindex_select" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [524288] j < bounds "candidate_vscatter_add"
    have supported : 524288≤bounds "candidate_vscatter_add" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported


theorem in_bounds : (IO.FP.io Word).InBounds bounds vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun k j _=>scratch_bound k j⟩
  intro r absent
  unfold bounds
  rw [if_neg absent]

#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness
end
end VeriTile.Bench.PretrainKernels.local_permute
