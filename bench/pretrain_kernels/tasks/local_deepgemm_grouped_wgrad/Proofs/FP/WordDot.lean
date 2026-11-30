import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Triton.Float.PrecisionIdentityLaws
import VeriTile.Triton.Float.CountConversionExact
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import Mathlib.Data.Rat.Cast.Lemmas


namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev negativeTiny : FP.Value .bf16 := FP.Value.ofBits .bf16 0x9a80
abbrev positiveTiny : FP.Value .bf16 := FP.Value.ofBits .bf16 0x1a80
abbrev productTiny : FP.Value .fp32 := FP.Value.ofBits .fp32 0x80000002
abbrev sumTiny : FP.Value .fp32 := FP.Value.ofBits .fp32 0x80000100
abbrev positiveZero := FP.Value.zero .bf16
abbrev negativeZero := FP.Value.zero .bf16 Bool.true

theorem tiny_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue negativeTiny)
      (FP.cast .fp32 .ieeeValue positiveTiny) = productTiny := by decide +kernel
theorem tiny_sum :
    (List.range 128).foldl (fun acc _ => FP.add .ieeeValue acc productTiny)
      (FP.Value.zero .fp32) = sumTiny := by decide +kernel
theorem narrow_tiny : FP.cast .bf16 .ieeeValue sumTiny = negativeZero := by decide +kernel
theorem pad_left : FP.add .ieeeValue positiveZero negativeZero = positiveZero := by decide +kernel
theorem pad_right : FP.add .ieeeValue negativeZero positiveZero = positiveZero := by decide +kernel
theorem distinct : positiveZero ≠ negativeZero := by decide +kernel

abbrev paramTiny : FP.Value .bf16 := FP.Value.ofBits .bf16 0x1c80
abbrev dataTiny : FP.Value .bf16 := FP.Value.ofBits .bf16 0x9c80
abbrev literalScale : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3ca3d70a
abbrev scale : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3ca4
abbrev scaled : FP.Value .bf16 := FP.Value.ofBits .bf16 0x19a4
abbrev dxProduct : FP.Value .fp32 := FP.Value.ofBits .fp32 0x8000000a
abbrev dxSum : FP.Value .fp32 := FP.Value.ofBits .fp32 0x80001900

theorem scale_round : FP.round .fp32 .ieeeValue (1/50 : Rat) = literalScale := by decide +kernel
theorem scale_narrow : FP.cast .bf16 .ieeeValue literalScale = scale := by decide +kernel
theorem param_scaled : FP.mul .ieeeValue paramTiny scale = scaled := by decide +kernel
theorem dx_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue dataTiny)
      (FP.cast .fp32 .ieeeValue scaled) = dxProduct := by decide +kernel
theorem dx_sum :
    (List.range 640).foldl (fun acc _ => FP.add .ieeeValue acc dxProduct)
      (FP.Value.zero .fp32) = dxSum := by decide +kernel
theorem narrow_dx : FP.cast .bf16 .ieeeValue dxSum = negativeZero := by decide +kernel

#axiomsClean tiny_product
#axiomsClean tiny_sum
#axiomsClean narrow_tiny
#axiomsClean pad_left
#axiomsClean pad_right
#axiomsClean distinct
#axiomsClean scale_round
#axiomsClean scale_narrow
#axiomsClean param_scaled
#axiomsClean dx_product
#axiomsClean dx_sum
#axiomsClean narrow_dx
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev Carrier := FP.PrecisionIdentityLaws.CastValue

/-- Actual BF16 and FP32 words retain their separate carrier components.
Only unused operations and malformed-format carrier cases remain supplied by
rest. Every arithmetic operation used by these graphs is strict nearest-even. -/
def word (rest : Algebra Carrier) : Algebra Carrier := by
  classical
  exact {rest with
    literal := fun p dtype value =>
      if value=0 then if dtype=.bf16 then .inl positiveZero else .inr (FP.Value.zero .fp32)
      else if value=0.02 then if dtype=.bf16 then .inl scale else .inr literalScale
      else rest.literal p dtype value
    cast := fun p src dst value =>
      if src=dst then value else match src,dst,value with
      | .bf16,.fp32,.inl x | .bf16,.real,.inl x => .inr (FP.cast .fp32 .ieeeValue x)
      | .fp32,.bf16,.inr x | .real,.bf16,.inr x => .inl (FP.cast .bf16 .ieeeValue x)
      | _,_,_ => rest.cast p src dst value
    binary := fun p dtype operation left right =>
      match dtype,operation,left,right with
      | .fp32,.add,.inr x,.inr y | .real,.add,.inr x,.inr y => .inr (FP.add .ieeeValue x y)
      | .fp32,.mul,.inr x,.inr y | .real,.mul,.inr x,.inr y => .inr (FP.mul .ieeeValue x y)
      | .bf16,.add,.inl x,.inl y => .inl (FP.add .ieeeValue x y)
      | .bf16,.mul,.inl x,.inl y => .inl (FP.mul .ieeeValue x y)
      | _,_,_,_ => rest.binary p dtype operation left right }

def model (rest : Algebra Carrier) : Algebra Carrier :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model (word rest)

theorem scale_real : (0.02 : ℝ) = ((1/50 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 2 Bool.true 2]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)

theorem model_add16 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .bf16) :
    (model rest).binary p .bf16 .add (.inl a) (.inl b) = .inl (FP.add .ieeeValue a b) := rfl
theorem model_mul16 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .bf16) :
    (model rest).binary p .bf16 .mul (.inl a) (.inl b) = .inl (FP.mul .ieeeValue a b) := rfl
theorem model_add32 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .fp32 .add (.inr a) (.inr b) = .inr (FP.add .ieeeValue a b) := rfl
theorem model_mul32 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .fp32 .mul (.inr a) (.inr b) = .inr (FP.mul .ieeeValue a b) := rfl

theorem model_load (rest : Algebra Carrier) (a : Carrier) : (model rest).fp32Load a=a := rfl

theorem literal_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0 = .inr (FP.Value.zero .fp32) := by
  simp [model,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,word]

theorem literal_zero32 (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .fp32 0 = .inr (FP.Value.zero .fp32) := by
  simp [model,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,word]

theorem literal_scale (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0.02 = .inr literalScale := by
  norm_num [model,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,word] <;> simp

theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (a : Carrier) :
    (model rest).cast p d d a=a :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same (word rest) p d a

theorem cast_narrow (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .fp32 .bf16 (.inr a) = .inl (FP.cast .bf16 .ieeeValue a) := rfl
theorem cast_narrow_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (.inr a) = .inl (FP.cast .bf16 .ieeeValue a) := rfl

theorem cast_widen32 (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .bf16) :
    (model rest).cast p .bf16 .fp32 (.inl a) = .inr (FP.cast .fp32 .ieeeValue a) := rfl
#axiomsClean cast_widen32

theorem dot_supported (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
        .bf16 .bf16 [] a b) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.supported
    (word rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩) (batch := []) (m := m) (k := k) (n := n) a b

#axiomsClean scale_real
#axiomsClean model_add16
#axiomsClean model_mul16
#axiomsClean model_add32
#axiomsClean model_mul32
#axiomsClean literal_zero32
#axiomsClean model_load
#axiomsClean literal_zero
#axiomsClean literal_scale
#axiomsClean cast_same
#axiomsClean cast_narrow
#axiomsClean cast_narrow_real
#axiomsClean dot_supported
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem fold_length {α β γ : Type} (xs : List β) (ys : List γ)
    (length : xs.length=ys.length) (f : α → α) (initial : α) :
    xs.foldl (fun acc _ => f acc) initial = ys.foldl (fun acc _ => f acc) initial := by
  induction xs generalizing ys initial with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      have lengths : xs.length=ys.length := by simpa using length
      simpa only [List.foldl_cons] using ih ys lengths (f initial)

theorem fold_inr {β : Type} (rest : Algebra Carrier) (xs : List β)
    (p : Option ComputeDType) (product initial : FP.Value .fp32) :
    xs.foldl (fun acc _ => (model rest).binary p .fp32 .add acc (.inr product)) (.inr initial) =
      .inr (xs.foldl (fun acc _ => FP.add .ieeeValue acc product) initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.foldl_cons,model_add32] using ih (FP.add .ieeeValue initial product)

theorem constant_dot (rest : Algebra Carrier) {m k n : Nat} (a b : FP.Value .bf16)
    (i : TileIndex [m,n]) :
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := m) (k := k) (n := n) (fun _ => .inl a) (fun _ => .inl b) i =
    .inr ((List.finRange k).foldl (fun acc _ => FP.add .ieeeValue acc
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue a) (FP.cast .fp32 .ieeeValue b)))
      (FP.Value.zero .fp32)) := by
  simp only [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values,
    ofFloat,toFloat]
  change (List.finRange k).foldl (fun acc _ =>
    (model rest).binary (some .fp32) .fp32 .add acc
      ((model rest).binary (some .fp32) .fp32 .mul
        ((model rest).cast (some .fp32) .bf16 .fp32 (.inl a))
        ((model rest).cast (some .fp32) .bf16 .fp32 (.inl b))))
      ((model rest).literal (some .fp32) .fp32 0) = _
  simp only [cast_widen32,model_mul32,literal_zero32]
  exact fold_inr rest (List.finRange k) (some .fp32) _ _

theorem constant_wgrad_dot (rest : Algebra Carrier) {m n : Nat} (i : TileIndex [m,n]) :
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := m) (k := 128) (n := n)
      (fun _ => .inl negativeTiny) (fun _ => .inl positiveTiny) i = .inr sumTiny := by
  rw [constant_dot,tiny_product]
  rw [fold_length (List.finRange 128) (List.range 128) (by simp),tiny_sum]

theorem constant_dx_dot (rest : Algebra Carrier) {m n : Nat} (i : TileIndex [m,n]) :
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := m) (k := 640) (n := n)
      (fun _ => .inl dataTiny) (fun _ => .inl scaled) i = .inr dxSum := by
  rw [constant_dot,dx_product]
  rw [fold_length (List.finRange 640) (List.range 640) (by simp),dx_sum]

#axiomsClean fold_length
#axiomsClean fold_inr
#axiomsClean constant_dot
#axiomsClean constant_wgrad_dot
#axiomsClean constant_dx_dot
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot