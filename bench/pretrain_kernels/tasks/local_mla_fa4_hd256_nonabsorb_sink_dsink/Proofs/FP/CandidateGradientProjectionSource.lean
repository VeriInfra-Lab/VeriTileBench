import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def names : Renaming :=
  ⟨([("r62_row", "r77_row"), ("r62_col", "r77_col"), ("r62_lane", "r77_lane"),
     ("r62_left", "r77_left"), ("r62_right", "r77_right"), ("r62_value", "r77_value")] :
      List (RegName × RegName)).foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    (Equiv.swap ("vto_copy_6" : RegionName) "candidate_vto_copy_6").trans
      (Equiv.swap "vmm_5" "candidate_vmm_4")⟩

abbrev projectionCode := (ReferenceGradientProjection.code 256 2048).surfaceBody
abbrev target := (Kernels.candidate.surfaceBody.drop 398).take 8

private def code : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r77_row = tl.arange($(256))
    r77_col = tl.arange($(2048))
    r77_lane = tl.arange($(512))
    r77_left = tl.load($(input1_ptr) + ((((((r77_row[:, None] * $(512)) + r77_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + (((((r77_row[:, None] * $(512)) + r77_lane[None, :]) / $(512)) % $(128)) * $(512)) + (((r77_row[:, None] * $(512)) + r77_lane[None, :]) % $(512))), dtype=tl.bfloat16)
    r77_right = tl.load($(candidate_vto_copy_6_ptr) + (((r77_lane[:, None] % $(512)) * $(2048)) + (r77_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r77_value = tl.dot(r77_left, r77_right)
    r77_value = r77_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r77_row[:, None] * $(2048)) + r77_col[None, :]), r77_value)
  }

private theorem binding : ProgramCorrespondence names projectionCode code.surfaceBody := by
  prove_register_correspondence

private theorem layout : code.surfaceBody = target := rfl

theorem source : ProgramCorrespondence names projectionCode target := layout ▸ binding

#axiomsClean source
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjectionSource
