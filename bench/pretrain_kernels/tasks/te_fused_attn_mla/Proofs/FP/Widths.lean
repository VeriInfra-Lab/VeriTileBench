import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 9500000

def original0Width (n : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where((r0_z % $(128)) >= ((r0_z / $(128)) % $(128)) + $(1), true, false)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vtriu_ptr) + r0_z, r0_value)
  }

theorem original0_width : (original0Width 16384).surfaceBody = original0.surfaceBody := rfl

def original1Width (n : Nat) : ComputeKernel :=
  let vtriu_ptr : RegionName := "vtriu"
  let vmasked_fill_ptr : RegionName := "vmasked_fill"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.where(tl.load($(vtriu_ptr) + ((((r1_z / $(128)) % $(128)) * $(128)) + (r1_z % $(128))), dtype=tl.int1), tl.cast(-338953138925153547590470800371487866880.0, tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vmasked_fill_ptr) + r1_z, r1_value)
  }

theorem original1_width : (original1Width 32768).surfaceBody = original1.surfaceBody := rfl

def original3Width (n : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(vbmm_ptr) + ((((r3_z / $(65536)) % $(2)) * $(65536)) + (((r3_z / $(16384)) % $(4)) * $(16384)) + (((r3_z / $(128)) % $(128)) * $(128)) + (r3_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vmul_ptr) + r3_z, r3_value)
  }

theorem original3_width : (original3Width 131072).surfaceBody = original3.surfaceBody := rfl

def original4Width (n : Nat) : ComputeKernel :=
  let vmasked_fill_ptr : RegionName := "vmasked_fill"
  let vmul_ptr : RegionName := "vmul"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(vmul_ptr) + ((((r4_z / $(65536)) % $(2)) * $(65536)) + (((r4_z / $(16384)) % $(4)) * $(16384)) + (((r4_z / $(128)) % $(128)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16) + tl.load($(vmasked_fill_ptr) + ((((r4_z / $(65536)) % $(2)) * $(16384)) + (((r4_z / $(128)) % $(128)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
  }

theorem original4_width : (original4Width 131072).surfaceBody = original4.surfaceBody := rfl

def original5Width (n : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.load($(vadd_ptr) + ((((r5_z / $(65536)) % $(2)) * $(65536)) + (((r5_z / $(16384)) % $(4)) * $(16384)) + (((r5_z / $(128)) % $(128)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vto_copy_ptr) + r5_z, r5_value)
  }

theorem original5_width : (original5Width 131072).surfaceBody = original5.surfaceBody := rfl

def original7Width (n : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r7_z = tl.arange($(n))
    r7_value = tl.load($(vsoftmax_ptr) + ((((r7_z / $(65536)) % $(2)) * $(65536)) + (((r7_z / $(16384)) % $(4)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.bfloat16)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vto_copy_1_ptr) + r7_z, r7_value)
  }

theorem original7_width : (original7Width 131072).surfaceBody = original7.surfaceBody := rfl

def original9Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_1_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(128)) % $(4)) * $(16384)) + (((z / $(512)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem original9_width : (original9Width 131072).surfaceBody = original9.surfaceBody := rfl

def candidate0Width (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(98304)) % $(2)) * $(98304)) + (((r0_z / $(24576)) % $(4)) * $(24576)) + (((r0_z / $(192)) % $(128)) * $(192)) + (r0_z % $(192))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

theorem candidate0_width : (candidate0Width 196608).surfaceBody = candidate0.surfaceBody := rfl

def candidate1Width (n : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.load($(input1_ptr) + ((((r1_z / $(98304)) % $(2)) * $(98304)) + (((r1_z / $(24576)) % $(4)) * $(24576)) + (((r1_z / $(192)) % $(128)) * $(192)) + (r1_z % $(192))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r1_z, r1_value)
  }

theorem candidate1_width : (candidate1Width 196608).surfaceBody = candidate1.surfaceBody := rfl

def candidate3Width (n : Nat) : ComputeKernel :=
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(candidate_vbmm_ptr) + ((((r3_z / $(65536)) % $(2)) * $(65536)) + (((r3_z / $(16384)) % $(4)) * $(16384)) + (((r3_z / $(128)) % $(128)) * $(128)) + (r3_z % $(128))), dtype=tl.float32) * 0.07216878364870323)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r3_z, r3_value)
  }

theorem candidate3_width : (candidate3Width 131072).surfaceBody = candidate3.surfaceBody := rfl

def candidate4Width (n : Nat) : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.cast((r4_z % $(128)), tl.int64) > tl.cast(((r4_z / $(128)) % $(128)), tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vgt_ptr) + r4_z, r4_value)
  }

theorem candidate4_width : (candidate4Width 16384).surfaceBody = candidate4.surfaceBody := rfl

def candidate5Width (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vmasked_fill_ptr : RegionName := "candidate_vmasked_fill"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r5_z / $(128)) % $(128)) * $(128)) + (r5_z % $(128))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_ptr) + ((((r5_z / $(65536)) % $(2)) * $(65536)) + (((r5_z / $(16384)) % $(4)) * $(16384)) + (((r5_z / $(128)) % $(128)) * $(128)) + (r5_z % $(128))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vmasked_fill_ptr) + r5_z, r5_value)
  }

theorem candidate5_width : (candidate5Width 131072).surfaceBody = candidate5.surfaceBody := rfl

def candidate7Width (n : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r7_z = tl.arange($(n))
    r7_value = tl.load($(candidate_vsoftmax_ptr) + ((((r7_z / $(65536)) % $(2)) * $(65536)) + (((r7_z / $(16384)) % $(4)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.bfloat16)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(candidate_vto_copy_2_ptr) + r7_z, r7_value)
  }

theorem candidate7_width : (candidate7Width 131072).surfaceBody = candidate7.surfaceBody := rfl

def candidate9Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vbmm_1_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(128)) % $(4)) * $(16384)) + (((z / $(512)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate9_width : (candidate9Width 131072).surfaceBody = candidate9.surfaceBody := rfl

end
end VeriTile.Triton.FP.TEMlaPair.Forward
