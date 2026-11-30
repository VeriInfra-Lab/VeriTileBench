import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceSum

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (reduceIndex)

noncomputable section

open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

abbrev Supports (M : Algebra Word) : Prop :=
  ∀ (p : Option ComputeDType) {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (xs : Values Word .bf16 shape), M.reduceSumTyped p .bf16 ax keep xs =
      some fun out => store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun acc lane => FP.add .ieeeValue acc (xs (reduceIndex ax keep out lane)).bf) plus16)

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceSum
