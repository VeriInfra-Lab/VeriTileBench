import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import VeriTile.Triton.Float.MaximumExact

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16 plus16 negativeInput)
noncomputable section

def zero32 : FP.Value .fp32 := FP.Value.zero .fp32
def negative32 : FP.Value .fp32 := FP.Value.zero .fp32 Bool.true
def one32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f800000
def six32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x40c00000
def uniform32 : FP.Value .fp32 := FP.div .ieeeValue one32 six32
def weight16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue uniform32
def widenedWeight : FP.Value .fp32 := FP.cast .fp32 .ieeeValue weight16

def reduceIndex {shape : TileShape} (ax : Fin shape.length) (keep : Bool) :
    TileIndex (TileShape.reduceShape shape ax keep) →
    Fin (TileShape.axisDim shape ax) → TileIndex shape :=
  match keep with
  | Bool.false => TileShape.insertAxisIndex shape ax
  | Bool.true => TileShape.replaceAxisIndex shape ax

def reduceSum {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (src : Values Word .real shape) : Values Word .real (TileShape.reduceShape shape ax keep) :=
  fun i=>store32 ((List.finRange (TileShape.axisDim shape ax)).foldl
    (fun a j=>FP.add .ieeeValue a (src (reduceIndex ax keep i j)).f32) zero32)

def reduceMax {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (src : Values Word .real shape) : Values Word .real (TileShape.reduceShape shape ax keep) :=
  fun i=>store32 ((List.finRange (TileShape.axisDim shape ax)).foldl
    (fun a j=>FP.MaximumExact.maximumValue a (src (reduceIndex ax keep i j)).f32)
    (FP.Value.infinity .fp32 Bool.true))

/-- Explicit software model for the probability weighting and the signed-zero witness.
The two signed zero formats are kept through their actual loads and casts. -/
def model (rest : Algebra Word) : Algebra Word :=
  let base := VeriTile.Triton.FP.PermutePair.profile rest
  {base with
    binary := fun p d op a b =>
      match d,op with
      | .real,.add | .fp32,.add => store32 (FP.add .ieeeValue a.f32 b.f32)
      | .real,.mul | .fp32,.mul => store32 (FP.mul .ieeeValue a.f32 b.f32)
      | .real,.sub | .fp32,.sub => store32 (FP.sub .ieeeValue a.f32 b.f32)
      | .real,.div | .fp32,.div => store32 (FP.div .ieeeValue a.f32 b.f32)
      | _,_ => base.binary p d op a b
    unary := fun p op a =>
      match op with
      | .exp => if a.f32=zero32 then store32 one32 else rest.unary p op a
      | _ => rest.unary p op a
    cast := fun p src dst a =>
      match src,dst with
      | .bf16,.real | .bf16,.fp32=>store32 (FP.cast .fp32 .ieeeValue a.bf)
      | .real,.bf16 => if a.binary64=minus64 then store16 minus16
        else store16 (FP.cast .bf16 .ieeeValue a.f32)
      | .real,.fp32 | .fp32,.real =>a
      | _,_ => base.cast p src dst a
    reduceSum := fun _=>reduceSum
    reduceMax := fun _=>reduceMax}

theorem uniformArithmetic :
    FP.sub .ieeeValue zero32 zero32=zero32 ∧
    ([one32,one32,one32,one32,one32,one32].foldl (FP.add .ieeeValue) zero32)=six32 ∧
    uniform32=FP.Value.ofBits .fp32 0x3e2aaaab ∧
    widenedWeight=FP.Value.ofBits .fp32 0x3e2b0000 := by
  decide +kernel

theorem signedProducts :
    FP.cast .fp32 .ieeeValue minus16=negative32 ∧
    FP.mul .ieeeValue negative32 zero32=negative32 ∧
    FP.mul .ieeeValue negative32 widenedWeight=negative32 ∧
    FP.add .ieeeValue zero32 negative32=zero32 := by
  decide +kernel

#axiomsClean uniformArithmetic
#axiomsClean signedProducts
end
end VeriTile.Triton.FP.PermuteProbabilityPair
