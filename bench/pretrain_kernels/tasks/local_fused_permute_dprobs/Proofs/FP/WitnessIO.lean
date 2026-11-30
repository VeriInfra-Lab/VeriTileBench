import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.IO

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample output_words_differ)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

namespace FPWitness

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>negativeInput

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i <;> rfl

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Word).buffers then
    if r ∈ (["candidate_vsum_2", "candidate_vcumsum", "candidate_vsub"] : List RegionName) then 128 else
    if r ∈ (["input0", "vtopk_value", "vtopk_index", "vto_copy_3", "candidate_vtopk_value", "candidate_vtopk_index", "candidate_vto_copy_3"] : List RegionName) then 1536 else
    if r ∈ (["candidate_vslice_backward"] : List RegionName) then 1537 else
    if r ∈ (["parameter0", "out", "vscatter", "vsort_value", "vsort_index", "vindex_put", "candidate_vscatter", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "candidate_vto_copy_7", "candidate_vcumsum_1", "candidate_vsub_1", "candidate_vadd", "candidate_vwhere", "candidate_vwhere_1", "candidate_vgather", "candidate_vwhere_4"] : List RegionName) then 32768 else
    0
  else 0

theorem input_bound (i : Fin (IO.FP.io Word).inputs.length)
    (j : TileIndex ((IO.FP.io Word).inputs[i]).shape) :
    (IO.FP.io Word).read i vals j < bounds (IO.FP.io Word).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [32768] j < bounds "parameter0"
    have supported : 32768≤bounds "parameter0" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "input0"
    have supported : 1536≤bounds "input0" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem output_bound (o : Fin (IO.FP.io Word).outputs.length)
    (j : TileIndex ((IO.FP.io Word).outputs[o]).shape) :
    (IO.FP.io Word).write o vals j < bounds (IO.FP.io Word).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [32768] j < bounds "out"
    have supported : 32768≤bounds "out" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem scratch_bound (k : Fin (IO.FP.io Word).scratch.length)
    (j : TileIndex ((IO.FP.io Word).scratch[k]).shape) :
    (IO.FP.io Word).scratchWrite k vals j < bounds (IO.FP.io Word).scratch[k].buf := by
  fin_cases k
  · change TileShape.linearIndex [1536] j < bounds "vtopk_value"
    have supported : 1536≤bounds "vtopk_value" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "vtopk_index"
    have supported : 1536≤bounds "vtopk_index" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vscatter"
    have supported : 32768≤bounds "vscatter" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "vto_copy_3"
    have supported : 1536≤bounds "vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vsort_value"
    have supported : 32768≤bounds "vsort_value" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vsort_index"
    have supported : 32768≤bounds "vsort_index" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vindex_put"
    have supported : 32768≤bounds "vindex_put" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "candidate_vtopk_value"
    have supported : 1536≤bounds "candidate_vtopk_value" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "candidate_vtopk_index"
    have supported : 1536≤bounds "candidate_vtopk_index" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vscatter"
    have supported : 32768≤bounds "candidate_vscatter" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "candidate_vto_copy_3"
    have supported : 1536≤bounds "candidate_vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_4"
    have supported : 32768≤bounds "candidate_vto_copy_4" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_5"
    have supported : 32768≤bounds "candidate_vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_6"
    have supported : 32768≤bounds "candidate_vto_copy_6" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [128] j < bounds "candidate_vsum_2"
    have supported : 128≤bounds "candidate_vsum_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [128] j < bounds "candidate_vcumsum"
    have supported : 128≤bounds "candidate_vcumsum" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [128] j < bounds "candidate_vsub"
    have supported : 128≤bounds "candidate_vsub" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_7"
    have supported : 32768≤bounds "candidate_vto_copy_7" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vcumsum_1"
    have supported : 32768≤bounds "candidate_vcumsum_1" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vsub_1"
    have supported : 32768≤bounds "candidate_vsub_1" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vadd"
    have supported : 32768≤bounds "candidate_vadd" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vwhere"
    have supported : 32768≤bounds "candidate_vwhere" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vwhere_1"
    have supported : 32768≤bounds "candidate_vwhere_1" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1537] j < bounds "candidate_vslice_backward"
    have supported : 1537≤bounds "candidate_vslice_backward" := by decide +kernel
    exact (show TileShape.linearIndex [1537] j<1537 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vgather"
    have supported : 32768≤bounds "candidate_vgather" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vwhere_4"
    have supported : 32768≤bounds "candidate_vwhere_4" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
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
end VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs
