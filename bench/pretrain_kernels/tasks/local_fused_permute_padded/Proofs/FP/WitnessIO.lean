import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute_padded.IO

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_padded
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
    if r ∈ (["vsum_3", "vadd_2", "vsub_3", "vfloor_divide_1", "vmul_1", "vcumsum_2", "vsub_4", "candidate_vsum_3", "candidate_vadd_2", "candidate_vsub_3", "candidate_vfloor_divide_1", "candidate_vmul_1", "candidate_vcumsum_2", "candidate_vsub_4"] : List RegionName) then 128 else
    if r ∈ (["vtopk_value", "vtopk_index", "candidate_vtopk_value", "candidate_vtopk_index"] : List RegionName) then 256 else
    if r ∈ (["vsum_4", "vany_2"] : List RegionName) then 1856 else
    if r ∈ (["parameter0", "vscatter", "vto_copy_6", "vto_copy_7", "vcumsum_3", "vsub_5", "vadd_3", "vwhere_4", "candidate_vscatter", "candidate_vto_copy_6", "candidate_vto_copy_7", "candidate_vto_copy_8", "candidate_vto_copy_9", "candidate_vcumsum_3", "candidate_vsub_5", "candidate_vadd_3", "candidate_vwhere_4", "candidate_vwhere_5"] : List RegionName) then 32768 else
    if r ∈ (["input0", "vto_copy_5", "candidate_vto_copy_5"] : List RegionName) then 524288 else
    if r ∈ (["out", "vindex", "vwhere_6"] : List RegionName) then 3801088 else
    if r ∈ (["candidate_vscatter_add_2"] : List RegionName) then 3803136 else
    if r ∈ (["veq", "vwhere_5"] : List RegionName) then 60817408 else
    if r ∈ (["candidate_vwhere_6"] : List RegionName) then 67108864 else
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
  · change TileShape.linearIndex [524288] j < bounds "input0"
    have supported : 524288≤bounds "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem output_bound (o : Fin (IO.FP.io Word).outputs.length)
    (j : TileIndex ((IO.FP.io Word).outputs[o]).shape) :
    (IO.FP.io Word).write o vals j < bounds (IO.FP.io Word).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [3801088] j < bounds "out"
    have supported : 3801088≤bounds "out" := by decide +kernel
    exact (show TileShape.linearIndex [3801088] j<3801088 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

theorem scratch_bound (k : Fin (IO.FP.io Word).scratch.length)
    (j : TileIndex ((IO.FP.io Word).scratch[k]).shape) :
    (IO.FP.io Word).scratchWrite k vals j < bounds (IO.FP.io Word).scratch[k].buf := by
  fin_cases k
  · change TileShape.linearIndex [256] j < bounds "vtopk_value"
    have supported : 256≤bounds "vtopk_value" := by decide +kernel
    exact (show TileShape.linearIndex [256] j<256 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [256] j < bounds "vtopk_index"
    have supported : 256≤bounds "vtopk_index" := by decide +kernel
    exact (show TileShape.linearIndex [256] j<256 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vscatter"
    have supported : 32768≤bounds "vscatter" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [524288] j < bounds "vto_copy_5"
    have supported : 524288≤bounds "vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vto_copy_6"
    have supported : 32768≤bounds "vto_copy_6" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vsum_3"
    have supported : 128≤bounds "vsum_3" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vadd_2"
    have supported : 128≤bounds "vadd_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vsub_3"
    have supported : 128≤bounds "vsub_3" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vfloor_divide_1"
    have supported : 128≤bounds "vfloor_divide_1" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vmul_1"
    have supported : 128≤bounds "vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vcumsum_2"
    have supported : 128≤bounds "vcumsum_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "vsub_4"
    have supported : 128≤bounds "vsub_4" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vto_copy_7"
    have supported : 32768≤bounds "vto_copy_7" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vcumsum_3"
    have supported : 32768≤bounds "vcumsum_3" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vsub_5"
    have supported : 32768≤bounds "vsub_5" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vadd_3"
    have supported : 32768≤bounds "vadd_3" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "vwhere_4"
    have supported : 32768≤bounds "vwhere_4" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [60817408] j < bounds "veq"
    have supported : 60817408≤bounds "veq" := by decide +kernel
    exact (show TileShape.linearIndex [60817408] j<60817408 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [60817408] j < bounds "vwhere_5"
    have supported : 60817408≤bounds "vwhere_5" := by decide +kernel
    exact (show TileShape.linearIndex [60817408] j<60817408 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [1856] j < bounds "vsum_4"
    have supported : 1856≤bounds "vsum_4" := by decide +kernel
    exact (show TileShape.linearIndex [1856] j<1856 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [1856] j < bounds "vany_2"
    have supported : 1856≤bounds "vany_2" := by decide +kernel
    exact (show TileShape.linearIndex [1856] j<1856 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [3801088] j < bounds "vindex"
    have supported : 3801088≤bounds "vindex" := by decide +kernel
    exact (show TileShape.linearIndex [3801088] j<3801088 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [3801088] j < bounds "vwhere_6"
    have supported : 3801088≤bounds "vwhere_6" := by decide +kernel
    exact (show TileShape.linearIndex [3801088] j<3801088 by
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
  · change TileShape.linearIndex [524288] j < bounds "candidate_vto_copy_5"
    have supported : 524288≤bounds "candidate_vto_copy_5" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_6"
    have supported : 32768≤bounds "candidate_vto_copy_6" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_7"
    have supported : 32768≤bounds "candidate_vto_copy_7" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_8"
    have supported : 32768≤bounds "candidate_vto_copy_8" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vsum_3"
    have supported : 128≤bounds "candidate_vsum_3" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vadd_2"
    have supported : 128≤bounds "candidate_vadd_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vsub_3"
    have supported : 128≤bounds "candidate_vsub_3" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vfloor_divide_1"
    have supported : 128≤bounds "candidate_vfloor_divide_1" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vmul_1"
    have supported : 128≤bounds "candidate_vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vcumsum_2"
    have supported : 128≤bounds "candidate_vcumsum_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [128] j < bounds "candidate_vsub_4"
    have supported : 128≤bounds "candidate_vsub_4" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vto_copy_9"
    have supported : 32768≤bounds "candidate_vto_copy_9" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vcumsum_3"
    have supported : 32768≤bounds "candidate_vcumsum_3" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vsub_5"
    have supported : 32768≤bounds "candidate_vsub_5" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vadd_3"
    have supported : 32768≤bounds "candidate_vadd_3" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vwhere_4"
    have supported : 32768≤bounds "candidate_vwhere_4" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [32768] j < bounds "candidate_vwhere_5"
    have supported : 32768≤bounds "candidate_vwhere_5" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j<32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [67108864] j < bounds "candidate_vwhere_6"
    have supported : 67108864≤bounds "candidate_vwhere_6" := by decide +kernel
    exact (show TileShape.linearIndex [67108864] j<67108864 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported
  · change TileShape.linearIndex [3803136] j < bounds "candidate_vscatter_add_2"
    have supported : 3803136≤bounds "candidate_vscatter_add_2" := by decide +kernel
    exact (show TileShape.linearIndex [3803136] j<3803136 by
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
end VeriTile.Bench.PretrainKernels.local_fused_permute_padded
