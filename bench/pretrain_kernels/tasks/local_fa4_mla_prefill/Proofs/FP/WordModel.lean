import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def largest16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x7f7f

def largest32 : FP.Value .fp32 := FP.cast .fp32 .ieeeValue largest16

def positiveInfinity : FP.Value .fp32 := FP.Value.infinity .fp32
def negativeInfinity : FP.Value .fp32 := FP.Value.infinity .fp32 Bool.true

def positiveInf16 : FP.Value .bf16 := FP.Value.infinity .bf16

def nan32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x7fc00000

def mask32 : FP.Value .fp32 := FP.round .fp32 .ieeeValue (-338953138925153547590470800371487866880 : Rat)

def mask16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue mask32

def scale32 : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (41666666666666664/1000000000000000000 : Rat)
def scale16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue scale32

/-- The exact source literals and elementary exponential values used by the
witness. Values at other arguments retain the supplied primitive exponential. -/
def elementary (rest : Algebra Word) : Algebra Word :=
  {rest with
    negInf := store32 negativeInfinity
    literal := fun p d x =>
      if x = -338953138925153547590470800371487866880.0 then store32 mask32
      else if x = 0.041666666666666664 then store32 scale32
      else rest.literal p d x
    unary := fun p op a =>
      match op with
      | .exp =>
        if a.f32.isNaN then store32 nan32
        else if a.f32 = negativeInfinity then store32 zero32
        else if a.f32 = positiveInfinity then store32 positiveInfinity
        else rest.unary p op a
      | _ => rest.unary p op a}

def arithmetic (rest : Algebra Word) : Algebra Word :=
  let base := VeriTile.Triton.FP.PermuteProbabilityPair.model (elementary rest)
  {base with
    binary := fun p d op a b =>
      match d,op with
      | .bf16,.mul => store16 (FP.mul .ieeeValue a.bf b.bf)
      | _,_ => base.binary p d op a b
    reduceSumTyped := fun p d {shape} ax keep values =>
      match d with
      | .real => some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceSum ax keep values)
      | .fp32 => some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceSum ax keep values)
      | other => base.reduceSumTyped p other ax keep values
    reduceMaxTyped := fun p d {shape} ax keep values =>
      match d with
      | .real => some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceMax ax keep values)
      | .fp32 => some (VeriTile.Triton.FP.PermuteProbabilityPair.reduceMax ax keep values)
      | other => base.reduceMaxTyped p other ax keep values}

def model (rest : Algebra Word) : Algebra Word :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model (arithmetic rest)

open VeriTile.Triton.FP.PermuteProbabilityPair (reduceSum reduceMax)

theorem sum_real (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceSumTyped p .real ax keep values = some (reduceSum ax keep values) := rfl

#axiomsClean sum_real

theorem sum_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceSumTyped p .fp32 ax keep values = some (reduceSum ax keep values) := rfl

#axiomsClean sum_fp32

theorem max_real (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceMaxTyped p .real ax keep values = some (reduceMax ax keep values) := rfl

#axiomsClean max_real

theorem max_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {shape : TileShape} (ax : Fin shape.length) (keep : Bool) (values : Values Word .real shape) :
    (model rest).reduceMaxTyped p .fp32 ax keep values = some (reduceMax ax keep values) := rfl

#axiomsClean max_fp32

theorem saturated_product :
    FP.mul .ieeeValue largest32 largest32=positiveInfinity ∧
    FP.cast .bf16 .ieeeValue positiveInfinity=positiveInf16 ∧
    FP.add .ieeeValue positiveInf16 mask16=positiveInf16 ∧
    FP.mul .ieeeValue positiveInf16 scale16=positiveInf16 ∧
    FP.cast .fp32 .ieeeValue positiveInf16=positiveInfinity := by
  decide +kernel

theorem finite_mask_and_scale :
    mask16=FP.Value.ofBits .bf16 0xff7f ∧
    scale16=FP.Value.ofBits .bf16 0x3d2b := by
  decide +kernel

theorem probability_words :
    FP.sub .ieeeValue positiveInfinity positiveInfinity=nan32 ∧
    FP.sub .ieeeValue (FP.Value.zero .fp32 Bool.true) positiveInfinity=negativeInfinity ∧
    FP.sub .ieeeValue negativeInfinity zero32=negativeInfinity ∧
    FP.sub .ieeeValue zero32 zero32=zero32 ∧
    FP.div .ieeeValue one32 one32=one32 ∧
    FP.div .ieeeValue zero32 one32=zero32 ∧
    FP.mul .ieeeValue nan32 zero32=nan32 := by
  decide +kernel

theorem output_words_differ :
    Cell.mk .bf16 (store16 (FP.cast .bf16 .ieeeValue nan32)) ≠ Cell.mk .bf16 (store16 plus16) := by
  intro same
  have bits := congrArg (fun c : Cell Word => (c.read .bf16).bf) same
  exact (show FP.cast .bf16 .ieeeValue nan32 ≠ plus16 by decide +kernel) bits

#axiomsClean saturated_product
#axiomsClean finite_mask_and_scale
#axiomsClean probability_words
#axiomsClean output_words_differ
end
end VeriTile.Triton.FP.FA4MLA
