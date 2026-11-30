import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Words

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceSum reduceMax)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (scalar values supported supported_real)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def literals (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) (x : ℝ) : Word :=
  if x=0.04419417382415922 then store32 projectionScale else
  if x=0.1 then store32 gammaScale else
  if x=1 then store32 one32 else
  if x=0.0625 then store32 inverse16 else
  if x=0.03125 then store32 (FP.Value.ofBits .fp32 0x3d000000) else
  if x=256 then store32 square32 else
  if x=0.000001 then store32 normEpsilon else
  if x=0.07216878364870322 then store32 scoreScale else
  rest.literal p d x

def elementary (rest : Algebra Word) : Algebra Word :=
  {rest with
    literal := literals rest
    unary := fun p op a =>
      match op with
      | .rsqrt => if a.f32=square32 then store32 inverse16 else rest.unary p op a
      | _ => rest.unary p op a}

def arithmetic (rest : Algebra Word) : Algebra Word :=
  let strict := FA4MLA.arithmetic (elementary rest)
  {strict with
    binary := fun p d op a b =>
      match d,op with
      | .bf16,.sub => store16 (FP.sub .ieeeValue a.bf b.bf)
      | _,_ => strict.binary p d op a b}

def model (rest : Algebra Word) : Algebra Word :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model (arithmetic rest)

theorem model_rsqrt (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).unary p .rsqrt (store32 square32)=store32 inverse16 := by
  change (if square32=square32 then store32 inverse16 else rest.unary p .rsqrt (store32 square32))=_
  rw [if_pos rfl]

theorem sum_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {sh : TileShape} (ax : Fin sh.length) (keep : Bool) (xs : Values Word .real sh) :
    (model rest).reduceSumTyped p .fp32 ax keep xs = some (reduceSum ax keep xs) := rfl

theorem sum_real (rest : Algebra Word) (p : Option ComputeDType)
    {sh : TileShape} (ax : Fin sh.length) (keep : Bool) (xs : Values Word .real sh) :
    (model rest).reduceSumTyped p .real ax keep xs = some (reduceSum ax keep xs) := rfl

theorem max_fp32 (rest : Algebra Word) (p : Option ComputeDType)
    {sh : TileShape} (ax : Fin sh.length) (keep : Bool) (xs : Values Word .real sh) :
    (model rest).reduceMaxTyped p .fp32 ax keep xs = some (reduceMax ax keep xs) := rfl

theorem max_real (rest : Algebra Word) (p : Option ComputeDType)
    {sh : TileShape} (ax : Fin sh.length) (keep : Bool) (xs : Values Word .real sh) :
    (model rest).reduceMaxTyped p .real ax keep xs = some (reduceMax ax keep xs) := rfl

theorem supported16 (rest : Algebra Word) (p : Option ComputeDType)
    {batch : TileShape} {m k n : Nat}
    (lhs : Values Word .bf16 (batch ++ [m,k]))
    (rhs : Values Word .bf16 (batch ++ [k,n])) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} lhs rhs =
      some (values (scalar (arithmetic rest)) .bf16 .bf16 batch lhs rhs) :=
  supported (arithmetic rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩) lhs rhs

theorem supported32 (rest : Algebra Word) (p : Option ComputeDType)
    {batch : TileShape} {m k n : Nat}
    (lhs : Values Word .real (batch ++ [m,k]))
    (rhs : Values Word .real (batch ++ [k,n])) :
    (model rest).dotTyped p .fp32 .fp32 .fp32 {} lhs rhs =
      some (values (scalar (arithmetic rest)) .fp32 .fp32 batch lhs rhs) :=
  supported (arithmetic rest) p .fp32 .fp32 (Or.inr ⟨rfl,rfl⟩) lhs rhs

theorem supportedUntyped (rest : Algebra Word) (p : Option ComputeDType)
    {batch : TileShape} {m k n : Nat}
    (lhs : Values Word .real (batch ++ [m,k])) (rhs : Values Word .real (batch ++ [k,n])) :
    (model rest).dot p lhs rhs =
      some (values (scalar (arithmetic rest)) .fp32 .fp32 batch lhs rhs) :=
  supported_real (arithmetic rest) p lhs rhs

theorem canonical_fp32_load (rest : Algebra Word) (w : Word) :
    (model rest).fp32Load w=w := rfl

#axiomsClean model_rsqrt
#axiomsClean sum_fp32
#axiomsClean sum_real
#axiomsClean max_fp32
#axiomsClean max_real
end
end VeriTile.Triton.FP.NonAbsorbWideScore
