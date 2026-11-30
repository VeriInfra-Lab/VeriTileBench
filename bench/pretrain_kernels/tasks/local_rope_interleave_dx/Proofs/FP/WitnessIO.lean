import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.IO

namespace VeriTile.Bench.PretrainKernels.local_rope_interleave_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 11000000

namespace FPWitness

def sample : State Word :=
  {VeriTile.Triton.FP.PermutePair.sample with mem := fun _ _=>Cell.mk .bf16 (store16 plus16)}

def vals : (IO.FP.io Word).Inputs := by
  refine Fin.cases ?_ (fun i=>Fin.elim0 i)
  exact fun _=>store16 plus16

theorem inputs : (IO.FP.io Word).InputCells vals sample := by
  intro i j _
  fin_cases i
  rfl

def bounds (r : RegionName) : Nat :=
  if r ∈ (IO.FP.io Word).buffers then
    if r ∈ (["vto_copy", "vdiv", "vpow_1", "vreciprocal", "vmul", "candidate_vto_copy", "candidate_vdiv", "candidate_vpow_1", "candidate_vreciprocal", "candidate_vmul"] : List RegionName) then 64 else
    if r ∈ (["vto_copy_2", "candidate_vcat"] : List RegionName) then 128 else
    if r ∈ (["vbmm", "candidate_vmul_1"] : List RegionName) then 8192 else
    if r ∈ (["vcat_1", "vcos", "vmul_3", "vsin", "vmul_4", "vto_copy_3", "vto_copy_4", "candidate_vcos", "candidate_vmul_3", "candidate_vsin", "candidate_vmul_4", "candidate_vto_copy_2", "candidate_vto_copy_3"] : List RegionName) then 16384 else
    if r ∈ (["vmul_13", "vmul_14", "vneg", "vmul_15", "vadd_2", "vmul_16", "vadd_3", "candidate_vneg_1"] : List RegionName) then 262144 else
    if r ∈ (["input0", "out", "vslice_backward", "vslice_backward_1", "vadd_4", "candidate_vindex_put", "candidate_vmul_7", "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vadd_1", "candidate_vmul_8", "candidate_vadd_2", "candidate_vslice_backward_2", "candidate_vadd_3"] : List RegionName) then 524288 else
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
  · change TileShape.linearIndex [64] j < bounds "vto_copy"
    have supported : 64≤bounds "vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "vdiv"
    have supported : 64≤bounds "vdiv" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "vpow_1"
    have supported : 64≤bounds "vpow_1" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "vreciprocal"
    have supported : 64≤bounds "vreciprocal" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "vmul"
    have supported : 64≤bounds "vmul" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [128] j < bounds "vto_copy_2"
    have supported : 128≤bounds "vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [8192] j < bounds "vbmm"
    have supported : 8192≤bounds "vbmm" := by decide +kernel
    exact (show TileShape.linearIndex [8192] j<8192 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vcat_1"
    have supported : 16384≤bounds "vcat_1" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vcos"
    have supported : 16384≤bounds "vcos" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vmul_3"
    have supported : 16384≤bounds "vmul_3" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vsin"
    have supported : 16384≤bounds "vsin" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vmul_4"
    have supported : 16384≤bounds "vmul_4" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vto_copy_3"
    have supported : 16384≤bounds "vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "vto_copy_4"
    have supported : 16384≤bounds "vto_copy_4" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vmul_13"
    have supported : 262144≤bounds "vmul_13" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vmul_14"
    have supported : 262144≤bounds "vmul_14" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vneg"
    have supported : 262144≤bounds "vneg" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vmul_15"
    have supported : 262144≤bounds "vmul_15" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vadd_2"
    have supported : 262144≤bounds "vadd_2" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vmul_16"
    have supported : 262144≤bounds "vmul_16" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "vadd_3"
    have supported : 262144≤bounds "vadd_3" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "vslice_backward"
    have supported : 524288≤bounds "vslice_backward" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "vslice_backward_1"
    have supported : 524288≤bounds "vslice_backward_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "vadd_4"
    have supported : 524288≤bounds "vadd_4" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "candidate_vto_copy"
    have supported : 64≤bounds "candidate_vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "candidate_vdiv"
    have supported : 64≤bounds "candidate_vdiv" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "candidate_vpow_1"
    have supported : 64≤bounds "candidate_vpow_1" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "candidate_vreciprocal"
    have supported : 64≤bounds "candidate_vreciprocal" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [64] j < bounds "candidate_vmul"
    have supported : 64≤bounds "candidate_vmul" := by decide +kernel
    exact (show TileShape.linearIndex [64] j<64 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [8192] j < bounds "candidate_vmul_1"
    have supported : 8192≤bounds "candidate_vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [8192] j<8192 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [128] j < bounds "candidate_vcat"
    have supported : 128≤bounds "candidate_vcat" := by decide +kernel
    exact (show TileShape.linearIndex [128] j<128 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vcos"
    have supported : 16384≤bounds "candidate_vcos" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vmul_3"
    have supported : 16384≤bounds "candidate_vmul_3" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vsin"
    have supported : 16384≤bounds "candidate_vsin" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vmul_4"
    have supported : 16384≤bounds "candidate_vmul_4" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vto_copy_2"
    have supported : 16384≤bounds "candidate_vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [16384] j < bounds "candidate_vto_copy_3"
    have supported : 16384≤bounds "candidate_vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j<16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vindex_put"
    have supported : 524288≤bounds "candidate_vindex_put" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vmul_7"
    have supported : 524288≤bounds "candidate_vmul_7" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [262144] j < bounds "candidate_vneg_1"
    have supported : 262144≤bounds "candidate_vneg_1" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j<262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vslice_backward"
    have supported : 524288≤bounds "candidate_vslice_backward" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vslice_backward_1"
    have supported : 524288≤bounds "candidate_vslice_backward_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vadd_1"
    have supported : 524288≤bounds "candidate_vadd_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vmul_8"
    have supported : 524288≤bounds "candidate_vmul_8" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vadd_2"
    have supported : 524288≤bounds "candidate_vadd_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vslice_backward_2"
    have supported : 524288≤bounds "candidate_vslice_backward_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j<524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le supported

  · change TileShape.linearIndex [524288] j < bounds "candidate_vadd_3"
    have supported : 524288≤bounds "candidate_vadd_3" := by decide +kernel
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
end VeriTile.Bench.PretrainKernels.local_rope_interleave_dx
