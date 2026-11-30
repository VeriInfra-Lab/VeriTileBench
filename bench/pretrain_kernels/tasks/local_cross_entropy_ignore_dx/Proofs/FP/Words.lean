import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5500000

abbrev neg32 := FP.Value.zero .fp32 Bool.true
abbrev neg16 := FP.Value.zero .bf16 Bool.true
abbrev pos16 := FP.Value.zero .bf16
abbrev lossCount := FP.Value.ofBits .fp32 0x44800000
abbrev reciprocalCount := FP.Value.ofBits .fp32 0x3a800000
abbrev negativeDeficit := FP.Value.ofBits .fp32 0xbf7fc000

def activeCell : Cell Carrier := Cell.mk .bool Bool.true

abbrev threshold := FP.Value.ofBits .fp32 0x3e000000

theorem thresholdLiteral (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0.125 = value32 threshold := by
  change (if FloatDType.real = .real ∧ (0.125 : ℝ) = 1/8 then value32 threshold else _) = _
  rw [if_pos ⟨rfl, by norm_num⟩]

theorem one_ge_threshold :
    (FP.lt .ieeeValue threshold one32 || FP.eq .ieeeValue threshold one32)=Bool.true := by
  decide +kernel

def zeroCell : Cell Carrier := Cell.mk .real (value32 zero32)
def negativeZeroCell : Cell Carrier := Cell.mk .real (value32 neg32)
def oneCell : Cell Carrier := Cell.mk .real (value32 one32)
def countCell : Cell Carrier := Cell.mk .real (value32 lossCount)
def probabilityCell : Cell Carrier := Cell.mk .real (value32 reciprocalCount)
def deficitCell : Cell Carrier := Cell.mk .real (value32 negativeDeficit)
def posStorage : Cell Carrier := Cell.mk .bf16 (value16 pos16)
def negStorage : Cell Carrier := Cell.mk .bf16 (value16 neg16)
def labelCell : Cell Carrier := Cell.mk .int 0

theorem widen_positive_zero : FP.cast .fp32 .ieeeValue pos16=zero32 := by decide +kernel
theorem widen_negative_zero : FP.cast .fp32 .ieeeValue neg16=neg32 := by decide +kernel
theorem narrow_positive_zero : FP.cast .bf16 .ieeeValue zero32=pos16 := by decide +kernel
theorem narrow_negative_zero : FP.cast .bf16 .ieeeValue neg32=neg16 := by decide +kernel
theorem positive_negative_zero : zero32.neg=neg32 := by decide +kernel
theorem negative_positive_zero : neg32.neg=zero32 := by decide +kernel
theorem subtract_zero : FP.sub .ieeeValue zero32 zero32=zero32 := by decide +kernel
theorem divide_signed_zero : FP.div .ieeeValue neg32 lossCount=neg32 := by decide +kernel
theorem multiply_signed_zero : FP.mul .ieeeValue neg32 one32=neg32 := by decide +kernel
theorem add_signed_zero : FP.add .ieeeValue neg32 zero32=zero32 := by decide +kernel
theorem add_zero_negative : FP.add .ieeeValue zero32 neg32=zero32 := by decide +kernel
theorem add_positive_zeros : FP.add .ieeeValue zero32 zero32=zero32 := by decide +kernel
theorem count_divide : FP.div .ieeeValue one32 lossCount=reciprocalCount := by decide +kernel
theorem count_subtract : FP.sub .ieeeValue reciprocalCount one32=negativeDeficit := by decide +kernel
theorem pos_times_upstream : FP.mul .ieeeValue reciprocalCount neg32=neg32 := by decide +kernel
theorem neg_times_upstream : FP.mul .ieeeValue negativeDeficit neg32=zero32 := by decide +kernel

def addOne (a : FP.Value .fp32) (_ : Unit) := FP.add .ieeeValue a one32

theorem finRange_unit (n : Nat) (seed : FP.Value .fp32) :
    (List.finRange n).foldl (fun a _ => FP.add .ieeeValue a one32) seed =
      (List.replicate n ()).foldl addOne seed := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,List.replicate_succ,List.foldl_cons]
    exact ih _

theorem sum_const_ones :
    (List.finRange 1024).foldl (fun a _=> FP.add .ieeeValue a one32) zero32=lossCount := by
  rw [finRange_unit]
  change (List.replicate (256+256+256+256) ()).foldl addOne zero32=_
  simp only [List.replicate_add,List.foldl_append]
  have chunk0 : (List.replicate 256 ()).foldl addOne zero32 = FP.Value.ofBits .fp32 0x43800000 := by decide +kernel
  have chunk1 : (List.replicate 256 ()).foldl addOne (FP.Value.ofBits .fp32 0x43800000) = FP.Value.ofBits .fp32 0x44000000 := by decide +kernel
  have chunk2 : (List.replicate 256 ()).foldl addOne (FP.Value.ofBits .fp32 0x44000000) = FP.Value.ofBits .fp32 0x44400000 := by decide +kernel
  have chunk3 : (List.replicate 256 ()).foldl addOne (FP.Value.ofBits .fp32 0x44400000) = lossCount := by decide +kernel
  rw [chunk0,chunk1,chunk2,chunk3]

theorem sum_const_zeros :
    (List.finRange 1024).foldl (fun a _=> FP.add .ieeeValue a zero32) zero32=zero32 := by
  apply fold_fixed
  intro _ _
  exact add_positive_zeros

theorem best_zero_value :
    (VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.best
        (n:=1024) (by decide) (fun _=>zero32)).val=0 := by decide +kernel

theorem uniform_zero_exp (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).unary p .exp (value32 zero32)=value32 one32 := by
  change value32 (FP.ExponentialExact.tlExp (expResidual rest) zero32)=_
  rw [exp_zero rest]

theorem realLiteralZero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0=value32 zero32 := by
  change (if FloatDType.real = .real ∧ (0 : ℝ) = 1/8 then _ else
    (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal p .real 0) = _
  rw [if_neg (fun h => (by norm_num : (0 : ℝ) ≠ 1/8) h.2)]
  change (if (0:ℝ)=128 then _ else if (0:ℝ)= -1/2 then _ else
    (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.base rest).literal p .real 0)=_
  norm_num
  change (if (0:ℝ)=0 then value32 zero32 else _)=_
  rw [if_pos rfl]

theorem realLiteralOne (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 1=value32 one32 := by
  change (if FloatDType.real = .real ∧ (1 : ℝ) = 1/8 then _ else
    (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal p .real 1) = _
  rw [if_neg (fun h => (by norm_num : (1 : ℝ) ≠ 1/8) h.2)]
  change (if (1:ℝ)=128 then _ else if (1:ℝ)= -1/2 then _ else
    (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.base rest).literal p .real 1)=_
  norm_num
  change (if (1:ℝ)=0 then _ else if (1:ℝ)=1 then value32 one32 else _)=_
  norm_num

theorem read_written {α : Type} [Inhabited α] (dtype : TileDType) (v : FP.Structural.Value α dtype) :
    (Cell.mk dtype v).read dtype = v := by simp [Cell.read]

theorem load_identity (rest : Algebra Carrier) (value : Carrier) :
    (model rest).fp32Load value=value := rfl

theorem real_cast_identity (rest : Algebra Carrier) (p : Option ComputeDType) (x : Carrier) :
    (model rest).cast p .real .real x=x := rfl

theorem max_const_zeros :
    (List.finRange 1024).foldl (fun a _=>FP.MaximumExact.maximumValue a zero32) inf32 = zero32 := by
  rw [List.finRange_succ,List.foldl_cons,max_inf_zero]
  apply fold_fixed
  intro _ _
  exact max_zero_zero


theorem widen_model (rest : Algebra Carrier) (p : Option ComputeDType) (x : FP.Value .bf16) :
    (model rest).cast p .bf16 .real (value16 x)=value32 (FP.cast .fp32 .ieeeValue x) := rfl

theorem narrow_model (rest : Algebra Carrier) (p : Option ComputeDType) (x : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (value32 x)=value16 (FP.cast .bf16 .ieeeValue x) := rfl

theorem sub_model (rest : Algebra Carrier) (p : Option ComputeDType) (x y : FP.Value .fp32) :
    (model rest).binary p .real .sub (value32 x) (value32 y)=value32 (FP.sub .ieeeValue x y) := rfl

theorem add_model (rest : Algebra Carrier) (p : Option ComputeDType) (x y : FP.Value .fp32) :
    (model rest).binary p .real .add (value32 x) (value32 y)=value32 (FP.add .ieeeValue x y) := rfl

theorem div_model (rest : Algebra Carrier) (p : Option ComputeDType) (x y : FP.Value .fp32) :
    (model rest).binary p .real .div (value32 x) (value32 y)=value32 (FP.div .ieeeValue x y) := rfl

theorem mul_model (rest : Algebra Carrier) (p : Option ComputeDType) (x y : FP.Value .fp32) :
    (model rest).binary p .real .mul (value32 x) (value32 y)=value32 (FP.mul .ieeeValue x y) := rfl

theorem neg_model (rest : Algebra Carrier) (p : Option ComputeDType) (x : FP.Value .fp32) :
    (model rest).unary p (.neg .real) (value32 x)=value32 x.neg := rfl

theorem realLiteralZeroDecimal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0.0=value32 zero32 := by
  rw [show (0.0 : ℝ)=0 by norm_num,realLiteralZero]

theorem realLiteralOneDecimal (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 1.0=value32 one32 := by
  rw [show (1.0 : ℝ)=1 by norm_num,realLiteralOne]

theorem uniform_maximum (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat)
    (i : TileIndex [rows]) :
    (model rest).reduceMax p (shape:=[rows,1024]) 1 Bool.false (fun _ => value32 zero32) i =
      value32 zero32 := by
  change value32 ((List.finRange 1024).foldl (fun a _ => FP.MaximumExact.maximumValue a zero32) inf32) = _
  rw [max_const_zeros]

theorem uniform_sum_one (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat)
    (i : TileIndex [rows]) :
    (model rest).reduceSum p (shape:=[rows,1024]) 1 Bool.false (fun _ => value32 one32) i =
      value32 lossCount := by
  change value32 ((List.finRange 1024).foldl (fun a _ => FP.add .ieeeValue a one32) zero32) = _
  rw [sum_const_ones]

theorem uniform_sum_zero (rest : Algebra Carrier) (p : Option ComputeDType) (rows : Nat)
    (i : TileIndex [rows]) :
    (model rest).reduceSum p (shape:=[rows,1024]) 1 Bool.false (fun _ => value32 zero32) i =
      value32 zero32 := by
  change value32 ((List.finRange 1024).foldl (fun a _ => FP.add .ieeeValue a zero32) zero32) = _
  rw [sum_const_zeros]

theorem distinct_outputs : posStorage≠negStorage := by
  intro h
  have numbered := congrArg (fun cell : Cell Carrier => (cell.read .bf16).1.bits.toNat) h
  exact (by decide +kernel : (0 : Nat) ≠ 32768) numbered

#axiomsClean best_zero_value
#axiomsClean sum_const_ones
#axiomsClean distinct_outputs
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
