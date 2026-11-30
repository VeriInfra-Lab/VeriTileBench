import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.FA4Shape
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (reduceIndex)
noncomputable section

/-- Keep the source BF16 reduction in its declared channel, with an explicit
ordered BF16 sum of the selected lanes. -/
def withBf16Sums (base : Algebra Word) : Algebra Word :=
  {base with
    reduceSumTyped := fun precision dtype {shape} ax keep values =>
      match dtype with
      | .bf16 =>
        some fun out =>
          store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
            (fun acc lane=>FP.add .ieeeValue acc (values (reduceIndex ax keep out lane)).bf) plus16)
      | other => base.reduceSumTyped precision other ax keep values}

end
end VeriTile.Triton.FP.FA4Shape
