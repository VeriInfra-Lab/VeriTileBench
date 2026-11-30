import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.UniformWords
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.ReductionModel
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.RowFold

namespace VeriTile.Triton.FP.MuonFusedUniform

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section

/-- Round the source literals at the selected FP32 scalar precision before
an explicit narrow cast. The untouched cases use the supplied scalar model. -/
def sourceLiteral (x : ℝ) : Option (FP.Value .fp32) :=
  if x = 0 then some zero32
  else if x = 1 then some (FP.Value.ofBits .fp32 0x3f800000)
  else if x = 0.050000000000000044 then some smooth
  else if x = 0.95 then some momentum
  else if x = 0.0000001 then some (FP.round .fp32 .ieeeValue (1 / 10000000 : Rat))
  else if x = 2.0315 then some (FP.round .fp32 .ieeeValue (20315 / 10000 : Rat))
  else if x = -4.775 then some (FP.round .fp32 .ieeeValue (-4775 / 1000 : Rat))
  else if x = 3.4445 then some growth
  else if x = 0.9999 then some (FP.round .fp32 .ieeeValue (9999 / 10000 : Rat))
  else if x = -0.03249615361854385 then some updateScale
  else none

def scalarModel (rest : Algebra Word) : Algebra Word :=
  let scalar := VeriTile.Triton.FP.PermuteProbabilityPair.model rest
  { scalar with
    literal := fun p d x =>
      match sourceLiteral x with
      | none => scalar.literal p d x
      | some v =>
        if d = .bf16 then store16 (to16 v) else store32 v
    fromNat := fun _ n => store32 (FP.round .fp32 .ieeeValue (n : Rat))
    fromInt := fun _ n => store32 (FP.round .fp32 .ieeeValue (n : Rat))
    binary := fun p d op a b =>
      match d, op with
      | .bf16, .add => store16 (FP.add .ieeeValue a.bf b.bf)
      | .bf16, .sub => store16 (FP.sub .ieeeValue a.bf b.bf)
      | .bf16, .mul => store16 (FP.mul .ieeeValue a.bf b.bf)
      | .bf16, .div => store16 (FP.div .ieeeValue a.bf b.bf)
      | .bf16, .max => store16 (FP.MaximumExact.Generic.maximumValue a.bf b.bf)
      | .real, .max | .fp32, .max => store32 (FP.MaximumExact.maximumValue a.f32 b.f32)
      | _, _ => scalar.binary p d op a b
    unary := fun p op a =>
      match op with
      | .neg .bf16 => store16 a.bf.neg
      | .neg .real | .neg .fp32 => store32 a.f32.neg
      | .sqrt => if a.f32 = zero32 then store32 zero32 else scalar.unary p op a
      | _ => scalar.unary p op a
    cast := fun p src dst a =>
      match src, dst with
      | .real, .bf16 | .fp32, .bf16 => store16 (to16 a.f32)
      | .bf16, .real | .bf16, .fp32 => store32 (to32 a.bf)
      | _, _ => scalar.cast p src dst a
    fma := fun
      | .fp32 => some fun a b c => store32 (FP.fma .ieeeValue a.f32 b.f32 c.f32)
      | other => scalar.fma other }

/-- The ordered dot and sum interpretations apply to the actual operands of
both FP programs. No operator substitutes an entire program. -/
def model (rest : Algebra Word) : Algebra Word :=
  ReductionModel.model (Graph.model (scalarModel rest))

theorem fma_fp32 (rest : Algebra Word) :
    (model rest).fma .fp32 = some (fun a b c => store32 (FP.fma .ieeeValue a.f32 b.f32 c.f32)) := rfl

theorem sqrt_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).unary p .sqrt (store32 zero32) = store32 zero32 := by
  simp [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, store32]

theorem positive_zero_from_bf16 : to32 zero16 = zero32 := by
  decide +kernel

theorem sqrt_zero_bf16 (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).unary p .sqrt (store16 zero16) = store32 zero32 := by
  have h : FP.cast .fp32 .ieeeValue zero16 = zero32 := positive_zero_from_bf16
  simp [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel,
    store16, h]

#axiomsClean fma_fp32
#axiomsClean sqrt_zero
#axiomsClean positive_zero_from_bf16
#axiomsClean sqrt_zero_bf16

private theorem zero_accumulation (rest : Algebra Word) (x y : Word)
    (zeroProduct : FP.mul .ieeeValue (to32 x.bf) (to32 y.bf) = zero32) :
    let M := Graph.scalar (scalarModel rest)
    M.binary (some .fp32) .fp32 .add (store32 zero32)
      (M.binary (some .fp32) .fp32 .mul
        (M.cast (some .fp32) .bf16 .fp32 x)
        (M.cast (some .fp32) .bf16 .fp32 y)) = store32 zero32 := by
  change store32 (FP.add .ieeeValue zero32 (FP.mul .ieeeValue (to32 x.bf) (to32 y.bf))) = _
  simpa only [zeroProduct] using congrArg store32
    (show FP.add .ieeeValue zero32 zero32 = zero32 from by decide +kernel)

theorem dot_zero (rest : Algebra Word) (p : Option ComputeDType)
    {m k n : Nat} (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (zeroProducts : ∀ (row : Fin m) (col : Fin n) (lane : Fin k),
      FP.mul .ieeeValue (to32 (left (row,lane,PUnit.unit)).bf)
        (to32 (right (lane,col,PUnit.unit)).bf) = zero32) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) left right =
      some (fun _ => store32 zero32) := by
  change (Graph.model (scalarModel rest)).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) left right = _
  rw [Graph.supported (scalarModel rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩)]
  congr 1
  funext i
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [Graph.values, toFloat]
  have seed : (Graph.scalar (scalarModel rest)).literal (some .fp32) .fp32 0 = store32 zero32 := by
    simp [Graph.scalar, scalarModel, sourceLiteral]
  rw [seed]
  apply VeriTile.Triton.FP.FA4MLA.foldl_fixed
  intro lane _
  exact zero_accumulation rest _ _ (zeroProducts row col lane)

theorem ordered_bf16_zero (rest : Algebra Word) (p : Option ComputeDType)
    (lanes : Nat) (laneValue : Fin lanes → Word)
    (allZero : ∀ i, laneValue i = store16 zero16) :
    ReductionModel.ordered (Graph.model (scalarModel rest)) p .bf16 lanes laneValue =
      store16 zero16 := by
  unfold ReductionModel.ordered
  have seed : (Graph.model (scalarModel rest)).literal p .bf16 0 = store16 zero16 := by
    have narrowZero : to16 zero32 = zero16 := by decide +kernel
    simp [Graph.model, Graph.scalar, scalarModel, sourceLiteral, narrowZero]
  rw [seed]
  apply VeriTile.Triton.FP.FA4MLA.foldl_fixed
  intro lane _
  rw [allZero] <;> exact congrArg store16
    (show FP.add .ieeeValue zero16 zero16 = zero16 from by decide +kernel)

theorem row_sum_zero (rest : Algebra Word) (p : Option ComputeDType)
    (rows lanes : Nat) (entries : Values Word .bf16 [rows, lanes])
    (allZero : ∀ i, entries i = store16 zero16) :
    (model rest).reduceSumTyped p .bf16 (shape := [rows, lanes]) (1 : Fin 2) Bool.false entries =
      some (fun _ => store16 zero16) := by
  refine (ReductionModel.row_sum (Graph.model (scalarModel rest)) p .bf16 rows lanes entries).trans ?_
  congr 1
  funext i
  exact ordered_bf16_zero rest p lanes
    (fun lane => entries (i.1,lane,PUnit.unit)) (fun lane => allZero (i.1,lane,PUnit.unit))

#axiomsClean dot_zero
#axiomsClean ordered_bf16_zero
#axiomsClean row_sum_zero

end
end VeriTile.Triton.FP.MuonFusedUniform
