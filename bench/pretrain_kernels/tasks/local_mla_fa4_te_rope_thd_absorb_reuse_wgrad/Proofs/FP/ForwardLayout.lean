import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardLayout

open VeriTile Triton

noncomputable section
set_option maxRecDepth 34000

private abbrev earlier := local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate.surfaceBody
private abbrev take (first count : Nat) := (earlier.drop first).take count

abbrev stage324 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(candidate_vcat_4_ptr) + ((((r63_z / $(64)) % $(48)) * $(512)) + (((r63_z / $(3072)) % $(8)) * $(64)) + (r63_z % $(64))), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(candidate_vto_copy_22_ptr) + r63_z, r63_value)
  }

abbrev stage418 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  triton {
    r79_z = tl.arange($(rows))
    r79_value = tl.load($(candidate_vcat_4_ptr) + ((((r79_z / $(64)) % $(16)) * $(512)) + (((r79_z / $(1024)) % $(8)) * $(64)) + (r79_z % $(64)) + $(24576)), dtype=tl.bfloat16)
    r79_value = r79_value.to(tl.float32)
    r79_value = tl.broadcast_to(r79_value, [$(rows)])
    tl.store($(candidate_vto_copy_27_ptr) + r79_z, r79_value)
  }

abbrev stage512 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = tl.load($(candidate_vcat_4_ptr) + ((((r95_z / $(64)) % $(64)) * $(512)) + (((r95_z / $(4096)) % $(8)) * $(64)) + (r95_z % $(64)) + $(32768)), dtype=tl.bfloat16)
    r95_value = r95_value.to(tl.float32)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(candidate_vto_copy_32_ptr) + r95_z, r95_value)
  }

abbrev donor : List ComputeStmt :=
  take 0 324 ++
    (stage324 24576).surfaceBody ++
    take 329 89 ++
    (stage418 8192).surfaceBody ++
    take 423 89 ++
    (stage512 32768).surfaceBody ++
    earlier.drop 517

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardLayout
