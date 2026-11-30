import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart5
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart6
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart7
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart8
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart9
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart10
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart11
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.CapacityPart12

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports : List RegionName := ports1 ++ (ports2 ++ (ports3 ++ (ports4 ++ (ports5 ++ (ports6 ++ (ports7 ++ (ports8 ++ (ports9 ++ (ports10 ++ (ports11 ++ (ports12)))))))))))

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r := by
  simp only [ports, List.mem_append] at seen
  rcases seen with p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12
  · exact capacity1 r p1
  · exact capacity2 r p2
  · exact capacity3 r p3
  · exact capacity4 r p4
  · exact capacity5 r p5
  · exact capacity6 r p6
  · exact capacity7 r p7
  · exact capacity8 r p8
  · exact capacity9 r p9
  · exact capacity10 r p10
  · exact capacity11 r p11
  · exact capacity12 r p12

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
