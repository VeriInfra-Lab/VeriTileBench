import bench.pretrain_kernels.tasks.local_mlp_fwd.Kernels
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.GenericStages
import bench.support.FP.DenseTile
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Model

namespace VeriTile.Triton.FP.MLPConcatFwd
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 6000


abbrev dot (rest : Algebra Carrier) : VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic.DotOracle :=
  fun a b=>VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest)) .bf16 .bf16 [] a b

abbrev profile := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model

theorem supports (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (profile rest).dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) a b=some (dot rest a b) :=
  VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.dot_supported rest p a b

def source (candidate : Bool) : ComputeKernel :=
  if candidate then VeriTile.Bench.PretrainKernels.local_mlp_fwd.Kernels.candidate else VeriTile.Bench.PretrainKernels.local_mlp_fwd.Kernels.original

def stageOriginal0 (rows : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vmul_ptr) + r0_z, r0_value)

  }

def stageOriginal1 (rows : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = (tl.load($(parameter1_ptr) + ((((r1_z / $(2048)) % $(6144)) * $(2048)) + (r1_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vmul_1_ptr) + r1_z, r1_value)

  }

def stageOriginal2 (rows : Nat) : ComputeKernel :=
  let parameter2_ptr : RegionName := "parameter2"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = (tl.load($(parameter2_ptr) + ((((r2_z / $(6144)) % $(2048)) * $(6144)) + (r2_z % $(6144))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(vmul_2_ptr) + r2_z, r2_value)

  }

def stageOriginal3 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r3_row = tl.arange($(rows))
    r3_col = tl.arange($(6144))
    r3_lane = tl.arange($(2048))
    r3_left = tl.load($(input0_ptr) + ((((((r3_row[:, None] * $(2048)) + r3_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r3_row[:, None] * $(2048)) + r3_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r3_row[:, None] * $(2048)) + r3_lane[None, :]) % $(2048))), dtype=tl.bfloat16)
    r3_right = tl.load($(vmul_ptr) + (((r3_col[None, :] % $(6144)) * $(2048)) + (r3_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.bfloat16)
    tl.store($(vmm_ptr) + ((r3_row[:, None] * $(6144)) + r3_col[None, :]), r3_value)

  }

def stageOriginal4 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    r4_row = tl.arange($(rows))
    r4_col = tl.arange($(6144))
    r4_lane = tl.arange($(2048))
    r4_left = tl.load($(input0_ptr) + ((((((r4_row[:, None] * $(2048)) + r4_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r4_row[:, None] * $(2048)) + r4_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r4_row[:, None] * $(2048)) + r4_lane[None, :]) % $(2048))), dtype=tl.bfloat16)
    r4_right = tl.load($(vmul_1_ptr) + (((r4_col[None, :] % $(6144)) * $(2048)) + (r4_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.bfloat16)
    tl.store($(vmm_1_ptr) + ((r4_row[:, None] * $(6144)) + r4_col[None, :]), r4_value)

  }

def stageOriginal5 (rows : Nat) : ComputeKernel :=
  let vmm_ptr : RegionName := "vmm"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.load($(vmm_ptr) + ((((r5_z / $(786432)) % $(2)) * $(786432)) + (((r5_z / $(6144)) % $(128)) * $(6144)) + (r5_z % $(6144))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r5_z, r5_value)

  }

def stageOriginal6 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsilu_ptr : RegionName := "vsilu"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(vto_copy_ptr) + ((((r6_z / $(786432)) % $(2)) * $(786432)) + (((r6_z / $(6144)) % $(128)) * $(6144)) + (r6_z % $(6144))), dtype=tl.float32) * tl.sigmoid(tl.load($(vto_copy_ptr) + ((((r6_z / $(786432)) % $(2)) * $(786432)) + (((r6_z / $(6144)) % $(128)) * $(6144)) + (r6_z % $(6144))), dtype=tl.float32)))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(vsilu_ptr) + r6_z, r6_value)

  }

def stageOriginal7 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.load($(vmm_1_ptr) + ((((r7_z / $(786432)) % $(2)) * $(786432)) + (((r7_z / $(6144)) % $(128)) * $(6144)) + (r7_z % $(6144))), dtype=tl.bfloat16)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vto_copy_1_ptr) + r7_z, r7_value)

  }

def stageOriginal8 (rows : Nat) : ComputeKernel :=
  let vsilu_ptr : RegionName := "vsilu"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(vsilu_ptr) + ((((r8_z / $(786432)) % $(2)) * $(786432)) + (((r8_z / $(6144)) % $(128)) * $(6144)) + (r8_z % $(6144))), dtype=tl.float32) * tl.load($(vto_copy_1_ptr) + ((((r8_z / $(786432)) % $(2)) * $(786432)) + (((r8_z / $(6144)) % $(128)) * $(6144)) + (r8_z % $(6144))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vmul_3_ptr) + r8_z, r8_value)

  }

def stageOriginal9 (rows : Nat) : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.load($(vmul_3_ptr) + ((((r9_z / $(786432)) % $(2)) * $(786432)) + (((r9_z / $(6144)) % $(128)) * $(6144)) + (r9_z % $(6144))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vto_copy_2_ptr) + r9_z, r9_value)

  }

def stageOriginal10 (rows : Nat) : ComputeKernel :=
  let vmul_2_ptr : RegionName := "vmul_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r10_row = tl.arange($(rows))
    r10_col = tl.arange($(2048))
    r10_lane = tl.arange($(6144))
    r10_left = tl.load($(vto_copy_2_ptr) + ((((((r10_row[:, None] * $(6144)) + r10_lane[None, :]) / $(786432)) % $(2)) * $(786432)) + (((((r10_row[:, None] * $(6144)) + r10_lane[None, :]) / $(6144)) % $(128)) * $(6144)) + (((r10_row[:, None] * $(6144)) + r10_lane[None, :]) % $(6144))), dtype=tl.bfloat16)
    r10_right = tl.load($(vmul_2_ptr) + (((r10_col[None, :] % $(2048)) * $(6144)) + (r10_lane[:, None] % $(6144))), dtype=tl.bfloat16)
    r10_value = tl.dot(r10_left, r10_right)
    r10_value = r10_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r10_row[:, None] * $(2048)) + r10_col[None, :]), r10_value)

  }

def stageOriginal11 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vmm_2_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

def stageCandidate0 (rows : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)

  }

def stageCandidate1 (rows : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = (tl.load($(parameter1_ptr) + ((((r1_z / $(2048)) % $(6144)) * $(2048)) + (r1_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vmul_1_ptr) + r1_z, r1_value)

  }

def stageCandidate2 (rows : Nat) : ComputeKernel :=
  let parameter2_ptr : RegionName := "parameter2"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = (tl.load($(parameter2_ptr) + ((((r2_z / $(6144)) % $(2048)) * $(6144)) + (r2_z % $(6144))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vmul_2_ptr) + r2_z, r2_value)

  }

def stageCandidate3 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.where(((r3_z / $(2048)) % $(12288)) < $(6144), tl.load($(candidate_vmul_ptr) + ((((((r3_z / $(2048)) % $(12288)) - $(0)) % $(6144)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16), tl.load($(candidate_vmul_1_ptr) + ((((((r3_z / $(2048)) % $(12288)) - $(6144)) % $(6144)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vcat_ptr) + r3_z, r3_value)

  }

def stageCandidate4 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r4_row = tl.arange($(rows))
    r4_col = tl.arange($(12288))
    r4_lane = tl.arange($(2048))
    r4_left = tl.load($(input0_ptr) + ((((((r4_row[:, None] * $(2048)) + r4_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r4_row[:, None] * $(2048)) + r4_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r4_row[:, None] * $(2048)) + r4_lane[None, :]) % $(2048))), dtype=tl.bfloat16)
    r4_right = tl.load($(candidate_vcat_ptr) + (((r4_col[None, :] % $(12288)) * $(2048)) + (r4_lane[:, None] % $(2048))), dtype=tl.bfloat16)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_ptr) + ((r4_row[:, None] * $(12288)) + r4_col[None, :]), r4_value)

  }

def stageCandidate5 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.load($(candidate_vmm_ptr) + ((((r5_z / $(786432)) % $(2)) * $(1572864)) + (((r5_z / $(6144)) % $(128)) * $(12288)) + (r5_z % $(6144))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r5_z, r5_value)

  }

def stageCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsilu_ptr : RegionName := "candidate_vsilu"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(candidate_vto_copy_ptr) + ((((r6_z / $(786432)) % $(2)) * $(786432)) + (((r6_z / $(6144)) % $(128)) * $(6144)) + (r6_z % $(6144))), dtype=tl.float32) * tl.sigmoid(tl.load($(candidate_vto_copy_ptr) + ((((r6_z / $(786432)) % $(2)) * $(786432)) + (((r6_z / $(6144)) % $(128)) * $(6144)) + (r6_z % $(6144))), dtype=tl.float32)))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vsilu_ptr) + r6_z, r6_value)

  }

def stageCandidate7 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.load($(candidate_vmm_ptr) + ((((r7_z / $(786432)) % $(2)) * $(1572864)) + (((r7_z / $(6144)) % $(128)) * $(12288)) + (r7_z % $(6144)) + $(6144)), dtype=tl.bfloat16)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_vto_copy_1_ptr) + r7_z, r7_value)

  }

def stageCandidate8 (rows : Nat) : ComputeKernel :=
  let candidate_vsilu_ptr : RegionName := "candidate_vsilu"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(candidate_vsilu_ptr) + ((((r8_z / $(786432)) % $(2)) * $(786432)) + (((r8_z / $(6144)) % $(128)) * $(6144)) + (r8_z % $(6144))), dtype=tl.float32) * tl.load($(candidate_vto_copy_1_ptr) + ((((r8_z / $(786432)) % $(2)) * $(786432)) + (((r8_z / $(6144)) % $(128)) * $(6144)) + (r8_z % $(6144))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r8_z, r8_value)

  }

def stageCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = tl.load($(candidate_vmul_3_ptr) + ((((r9_z / $(786432)) % $(2)) * $(786432)) + (((r9_z / $(6144)) % $(128)) * $(6144)) + (r9_z % $(6144))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vto_copy_2_ptr) + r9_z, r9_value)

  }

def stageCandidate10 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    r10_row = tl.arange($(rows))
    r10_col = tl.arange($(2048))
    r10_lane = tl.arange($(6144))
    r10_left = tl.load($(candidate_vto_copy_2_ptr) + ((((((r10_row[:, None] * $(6144)) + r10_lane[None, :]) / $(786432)) % $(2)) * $(786432)) + (((((r10_row[:, None] * $(6144)) + r10_lane[None, :]) / $(6144)) % $(128)) * $(6144)) + (((r10_row[:, None] * $(6144)) + r10_lane[None, :]) % $(6144))), dtype=tl.bfloat16)
    r10_right = tl.load($(candidate_vmul_2_ptr) + (((r10_col[None, :] % $(2048)) * $(6144)) + (r10_lane[:, None] % $(6144))), dtype=tl.bfloat16)
    r10_value = tl.dot(r10_left, r10_right)
    r10_value = r10_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_1_ptr) + ((r10_row[:, None] * $(2048)) + r10_col[None, :]), r10_value)

  }

def stageCandidate11 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vmm_1_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_code : (source Bool.false).surfaceBody =
      (stageOriginal0 12582912).surfaceBody ++
      (stageOriginal1 12582912).surfaceBody ++
      (stageOriginal2 12582912).surfaceBody ++
      (stageOriginal3 256).surfaceBody ++
      (stageOriginal4 256).surfaceBody ++
      (stageOriginal5 1572864).surfaceBody ++
      (stageOriginal6 1572864).surfaceBody ++
      (stageOriginal7 1572864).surfaceBody ++
      (stageOriginal8 1572864).surfaceBody ++
      (stageOriginal9 1572864).surfaceBody ++
      (stageOriginal10 256).surfaceBody ++
      (stageOriginal11 524288).surfaceBody := rfl

theorem candidate_code : (source Bool.true).surfaceBody =
      (stageCandidate0 12582912).surfaceBody ++
      (stageCandidate1 12582912).surfaceBody ++
      (stageCandidate2 12582912).surfaceBody ++
      (stageCandidate3 25165824).surfaceBody ++
      (stageCandidate4 256).surfaceBody ++
      (stageCandidate5 1572864).surfaceBody ++
      (stageCandidate6 1572864).surfaceBody ++
      (stageCandidate7 1572864).surfaceBody ++
      (stageCandidate8 1572864).surfaceBody ++
      (stageCandidate9 1572864).surfaceBody ++
      (stageCandidate10 256).surfaceBody ++
      (stageCandidate11 524288).surfaceBody := rfl


end
end VeriTile.Triton.FP.MLPConcatFwd
