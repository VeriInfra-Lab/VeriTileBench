import bench.pretrain_kernels.tasks.local_muon_param_update.Proofs.FP.SourceGraph
import bench.support.FP.DenseTile

/-! IEEE software profile for the decimal constants and rounding operations in
the AdamW witness. The square root witness reaches +0 in both executions. -/

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section

abbrev Word := FP.Value .fp32
abbrev posZero : Word := FP.Value.zero .fp32
abbrev negZero : Word := FP.Value.zero .fp32 Bool.true
abbrev decay : Word := FP.round .fp32 .ieeeValue (99999/100000)
abbrev beta1 : Word := FP.round .fp32 .ieeeValue (9999999999999998/100000000000000000)
abbrev beta2 : Word := FP.round .fp32 .ieeeValue (999/1000)
abbrev complement : Word := FP.round .fp32 .ieeeValue (10000000000000009/10000000000000000000)
abbrev rootScale : Word := FP.round .fp32 .ieeeValue (31622776601683805/1000000000000000000)
abbrev inverseRootScale : Word := FP.round .fp32 .ieeeValue (31622776601683782/1000000000000000)
abbrev epsilon : Word := FP.round .fp32 .ieeeValue (1/100000000)
abbrev stepSize : Word := FP.round .fp32 .ieeeValue (10000000000000002/1000000000000000000)

theorem source_decimal_values :
    (0.99999 : ℝ) = 99999/100000 ∧
    (0.09999999999999998 : ℝ) = 9999999999999998/100000000000000000 ∧
    (0.999 : ℝ) = 999/1000 ∧
    (0.0010000000000000009 : ℝ) = 10000000000000009/10000000000000000000 ∧
    (0.031622776601683805 : ℝ) = 31622776601683805/1000000000000000000 ∧
    (31.622776601683782 : ℝ) = 31622776601683782/1000000000000000 ∧
    (0.00000001 : ℝ) = 1/100000000 ∧
    (0.010000000000000002 : ℝ) = 10000000000000002/1000000000000000000 := by norm_num

def decimals : List (ℝ × Word) :=
  [(0.99999,decay),(0.09999999999999998,beta1),(0.999,beta2),(0.0010000000000000009,complement),
   (0.031622776601683805,rootScale),(31.622776601683782,inverseRootScale),(0.00000001,epsilon),
   (0.010000000000000002,stepSize),(-0.010000000000000002,stepSize.neg)]

def model (rest : Algebra Word) : Algebra Word :=
  let base := VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.model rest
  {base with
    literal := fun p d x => ((decimals.find? (fun entry=>decide (entry.1=x))).map Prod.snd).getD (base.literal p d x)
    unary := fun p op x => if op=.sqrt ∧ x=posZero then posZero else base.unary p op x}

theorem witness_words :
    FP.mul .ieeeValue negZero decay=negZero ∧
    FP.fma .ieeeValue negZero decay posZero=posZero ∧
    FP.add .ieeeValue negZero (FP.mul .ieeeValue stepSize.neg posZero)=negZero ∧
    FP.fma .ieeeValue stepSize.neg posZero posZero=posZero ∧ negZero≠posZero := by
  decide +kernel

#axiomsClean witness_words
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option linter.unusedSimpArgs false

theorem literals (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.99999=decay ∧
    (model rest).literal p .real 0.09999999999999998=beta1 ∧
    (model rest).literal p .real 0.999=beta2 ∧
    (model rest).literal p .real 0.0010000000000000009=complement ∧
    (model rest).literal p .real 0.031622776601683805=rootScale ∧
    (model rest).literal p .real 31.622776601683782=inverseRootScale ∧
    (model rest).literal p .real 0.00000001=epsilon ∧
    (model rest).literal p .real 0.010000000000000002=stepSize ∧
    (model rest).literal p .real (-0.010000000000000002)=stepSize.neg := by
  norm_num [model,decimals,List.find?]

theorem model_fma (rest : Algebra Word) : (model rest).fma .fp32=some (FP.fma .ieeeValue) := rfl

theorem model_load (rest : Algebra Word) : (model rest).fp32Load=id := rfl

theorem model_cast32 (rest : Algebra Word) (p : Option ComputeDType) (a : Word) :
    (model rest).cast p .real .real a=a :=
  VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.model_cast_same rest p .real a

theorem model_widen (rest : Algebra Word) (a : Word) : (model rest).cast none .bf16 .real a=a := rfl

theorem model_sqrt_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).unary p .sqrt posZero=posZero := by
  simp [model]

theorem model_literal_zero (rest : Algebra Word) :
    (model rest).literal none .real 0=posZero := by
  norm_num [model,decimals,List.find?,VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.model,
    Algebra.withDefaultPrecision,resolvePrecision,VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.base,
    FP.Software.scalarFP32,FP.Software.fp32Context]

theorem model_neg (rest : Algebra Word) (a : Word) :
    (model rest).unary none (.neg .real) a=a.neg := by
  have h : Unary.neg .real ≠ .sqrt := by decide
  rw [model]
  simp only [h,false_and,if_false]
  exact VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.model_neg rest a

theorem model_add (rest : Algebra Word) (a b : Word) :
    (model rest).binary none .real .add a b=FP.add .ieeeValue a b := rfl
theorem model_sub (rest : Algebra Word) (a b : Word) :
    (model rest).binary none .real .sub a b=FP.sub .ieeeValue a b := rfl
theorem model_mul (rest : Algebra Word) (a b : Word) :
    (model rest).binary none .real .mul a b=FP.mul .ieeeValue a b := rfl
theorem model_div (rest : Algebra Word) (a b : Word) :
    (model rest).binary none .real .div a b=FP.div .ieeeValue a b := rfl


theorem decimal_zero : (0.0 : ℝ)=0 := by norm_num

theorem model_literal_fp32_zero (rest : Algebra Word) :
    (model rest).literal (some .fp32) .real 0=posZero := by
  norm_num [model,decimals,List.find?,VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.model,
    Algebra.withDefaultPrecision,resolvePrecision,VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.base,
    FP.Software.scalarFP32,FP.Software.fp32Context]

theorem model_fp32_add (rest : Algebra Word) (a b : Word) :
    (model rest).binary (some .fp32) .real .add a b=FP.add .ieeeValue a b := rfl

theorem model_fp32_sub (rest : Algebra Word) (a b : Word) :
    (model rest).binary (some .fp32) .real .sub a b=FP.sub .ieeeValue a b := rfl

theorem model_fp32_mul (rest : Algebra Word) (a b : Word) :
    (model rest).binary (some .fp32) .real .mul a b=FP.mul .ieeeValue a b := rfl

theorem model_fp32_div (rest : Algebra Word) (a b : Word) :
    (model rest).binary (some .fp32) .real .div a b=FP.div .ieeeValue a b := rfl

#axiomsClean literals
#axiomsClean model_fma
#axiomsClean model_sqrt_zero
#axiomsClean model_literal_zero
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
