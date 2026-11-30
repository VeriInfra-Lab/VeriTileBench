import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex reduceSum)
noncomputable section

/-- IEEE casts and ordered sums for the BF16 scatter and FP32 readback. -/
def model (rest : Algebra Word) : Algebra Word :=
  let base := VeriTile.Triton.FP.PermutePair.profile rest
  {base with
    cast := fun p src dst x =>
      match src,dst with
      | .bf16,.real | .bf16,.fp32 => store32 (FP.cast .fp32 .ieeeValue x.bf)
      | .real,.fp32 | .fp32,.real => x
      | _,_ => base.cast p src dst x
    reduceSum := fun _=>reduceSum}

theorem zeroWords :
    FP.add .ieeeValue plus16 plus16=plus16 ∧
    FP.add .ieeeValue plus16 minus16=plus16 ∧
    FP.add .ieeeValue zero32 zero32=zero32 ∧
    FP.cast .fp32 .ieeeValue plus16=zero32 ∧
    FP.cast .bf16 .ieeeValue zero32=plus16 := by
  decide +kernel

theorem reduce_zero {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (v : Values Word .real shape) (i : TileIndex (TileShape.reduceShape shape ax keep))
    (zero : ∀ j, (v (reduceIndex ax keep i j)).f32=zero32) :
    reduceSum ax keep v i=store32 zero32 := by
  unfold reduceSum
  generalize List.finRange (TileShape.axisDim shape ax)=indices
  induction indices with
  | nil => rfl
  | cons j tail IH => simpa only [List.foldl_cons,zero j,zeroWords.2.2.1] using IH

#axiomsClean zeroWords
#axiomsClean reduce_zero
end
end VeriTile.Triton.FP.FusedPermutePair
