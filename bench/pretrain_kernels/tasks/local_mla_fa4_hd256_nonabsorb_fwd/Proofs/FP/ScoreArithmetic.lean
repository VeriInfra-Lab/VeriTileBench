import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton
open NonAbsorbWideScore (scoreWord inverse16 causalOff)
open FA4MLA (negativeInfinity)

def scaledHDScore : FP.Value .fp32 := FP.mul .ieeeValue scoreWord inverse16

def newCausalHDWord (i : Nat) : FP.Value .fp32 :=
  if causalOff i then negativeInfinity else scaledHDScore

end VeriTile.Triton.FP.HD256NonAbsorbScore
