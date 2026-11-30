import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.Model

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)

noncomputable section

def siluWith (M : Algebra Carrier) (g : Carrier) : Carrier :=
  let w := M.cast p32 .bf16 .real g
  M.cast none .real .bf16 (M.binary p32 .real .mul w (M.unary p32 .sigmoid w))

def activationWith (M : Algebra Carrier) (g u : Carrier) : Carrier :=
  M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul (siluWith M g) u)

end
end VeriTile.Triton.FP.MoETopKRenorm
