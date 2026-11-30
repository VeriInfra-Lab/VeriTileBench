import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.IO

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

namespace FPWitness

def sample : State Word :=
  let base := VeriTile.Triton.FP.PermutePair.sample
  {base with mem := fun r i =>
    if r="parameter1" then Cell.mk .bf16 (store16 plus16) else base.mem r i}

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun _=>store32 (FP.Value.zero .fp32)
  · exact fun _=>store16 plus16
  · exact fun _=>negativeInput

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i <;> rfl

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Word).buffers then
    if r ∈ (["candidate_vsum_2", "candidate_vcumsum", "candidate_vsub"] : List RegionName) then 128 else
    if r ∈ (["vtopk_value", "vtopk_index", "vremainder", "vsum_3", "candidate_vtopk_value", "candidate_vtopk_index"] : List RegionName) then 1536 else
    if r ∈ (["parameter0", "out", "vscatter", "vsort_value", "vsort_index", "vto_copy_7", "vsort_1_value", "vsort_1_index", "vindex_put", "vto_copy_10", "candidate_vscatter", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vcumsum_1", "candidate_vsub_1", "candidate_vadd", "candidate_vwhere", "candidate_vwhere_1", "candidate_vge", "candidate_vclamp_min", "candidate_vsum_4", "candidate_vto_copy_10"] : List RegionName) then 32768 else
    if r ∈ (["parameter1", "input0", "vto_copy_8", "vto_copy_9", "candidate_vto_copy_8", "candidate_vto_copy_9"] : List RegionName) then 524288 else
    if r ∈ (["vindex_select", "vto_copy_6", "vgather", "vmul_1"] : List RegionName) then 3145728 else
    if r ∈ (["candidate_vscatter_add"] : List RegionName) then 3147776 else
    if r ∈ (["candidate_vwhere_2", "candidate_vindex", "candidate_vto_copy_5", "candidate_vwhere_3", "candidate_vmul_1"] : List RegionName) then 67108864 else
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

  · change TileShape.linearIndex [524288] j < bounds "parameter1"
    have supported : 524288≤bounds "parameter1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "input0"
    have supported : 524288≤bounds "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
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

  · change TileShape.linearIndex [32768] j < bounds "vsort_value"
    have supported : 32768≤bounds "vsort_value" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vsort_index"
    have supported : 32768≤bounds "vsort_index" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "vremainder"
    have supported : 1536≤bounds "vremainder" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [3145728] j < bounds "vindex_select"
    have supported : 3145728≤bounds "vindex_select" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [3145728] j < bounds "vto_copy_6"
    have supported : 3145728≤bounds "vto_copy_6" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vto_copy_7"
    have supported : 32768≤bounds "vto_copy_7" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vsort_1_value"
    have supported : 32768≤bounds "vsort_1_value" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vsort_1_index"
    have supported : 32768≤bounds "vsort_1_index" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "vto_copy_8"
    have supported : 524288≤bounds "vto_copy_8" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "vto_copy_9"
    have supported : 524288≤bounds "vto_copy_9" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [3145728] j < bounds "vgather"
    have supported : 3145728≤bounds "vgather" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [3145728] j < bounds "vmul_1"
    have supported : 3145728≤bounds "vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [3145728] j<3145728 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [1536] j < bounds "vsum_3"
    have supported : 1536≤bounds "vsum_3" := by decide +kernel
    exact (show TileShape.linearIndex [1536] j<1536 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vindex_put"
    have supported : 32768≤bounds "vindex_put" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "vto_copy_10"
    have supported : 32768≤bounds "vto_copy_10" := by decide +kernel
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

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_1"
    have supported : 32768≤bounds "candidate_vto_copy_1" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_2"
    have supported : 32768≤bounds "candidate_vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_3"
    have supported : 32768≤bounds "candidate_vto_copy_3" := by decide +kernel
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

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_4"
    have supported : 32768≤bounds "candidate_vto_copy_4" := by decide +kernel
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

  · change TileShape.linearIndex [67108864] j < bounds "candidate_vwhere_2"
    have supported : 67108864≤bounds "candidate_vwhere_2" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [3147776] j < bounds "candidate_vscatter_add"
    have supported : 3147776≤bounds "candidate_vscatter_add" := by decide +kernel
    exact (show TileShape.linearIndex [3147776] j<3147776 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vge"
    have supported : 32768≤bounds "candidate_vge" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vclamp_min"
    have supported : 32768≤bounds "candidate_vclamp_min" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [67108864] j < bounds "candidate_vindex"
    have supported : 67108864≤bounds "candidate_vindex" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [67108864] j < bounds "candidate_vto_copy_5"
    have supported : 67108864≤bounds "candidate_vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [67108864] j < bounds "candidate_vwhere_3"
    have supported : 67108864≤bounds "candidate_vwhere_3" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vto_copy_8"
    have supported : 524288≤bounds "candidate_vto_copy_8" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vto_copy_9"
    have supported : 524288≤bounds "candidate_vto_copy_9" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [67108864] j < bounds "candidate_vmul_1"
    have supported : 67108864≤bounds "candidate_vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vsum_4"
    have supported : 32768≤bounds "candidate_vsum_4" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_10"
    have supported : 32768≤bounds "candidate_vto_copy_10" := by decide +kernel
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
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs
