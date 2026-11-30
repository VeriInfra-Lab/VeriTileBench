import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (reduceIndex)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
noncomputable section

def sumWords {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (values : Values Word .bf16 shape) :
    Values Word .bf16 (TileShape.reduceShape shape ax keep) :=
  fun out=>store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
    (fun acc lane=>FP.add .ieeeValue acc (values (reduceIndex ax keep out lane)).bf) plus16)

theorem supportsSum (rest : Algebra Word) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (v : Values Word .bf16 shape) :
    (model (withBf16Sums rest)).reduceSumTyped p .bf16 ax keep v=some (sumWords ax keep v) := rfl

#axiomsClean supportsSum
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
