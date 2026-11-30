import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import VeriTile.Triton.Float.ScalarOpsLaws
import VeriTile.Triton.Float.CastExact.SameFormat

namespace VeriTile.Triton.FP.RopeLayout
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar, values -> dotValues
noncomputable section

def castPosition (n : Nat) : Word := store32 (FP.round .fp32 .ieeeValue (n : Rat))

def phaseBase (rest : Algebra Word) : Algebra Word :=
  let base := VeriTile.Triton.FP.PermuteProbabilityPair.model rest
  {base with
    fromNat := fun _ n=>castPosition n
    fromInt := fun _ n=>store32 (FP.round .fp32 .ieeeValue (n : Rat))}

def model (rest : Algebra Word) : Algebra Word := graphModel (phaseBase rest)

theorem nat_position (rest : Algebra Word) (p : Option ComputeDType) (n : Nat) :
    (model rest).fromNat p n=castPosition n := rfl

theorem int_position (rest : Algebra Word) (p : Option ComputeDType) (n : Nat) :
    (model rest).fromInt p (Int.ofNat n)=castPosition n := by
  simp [model,graphModel,graphScalar,phaseBase,castPosition]

theorem ordered_single_product (rest : Algebra Word) (m n : Nat)
    (lhs : Values Word .real [m,1]) (rhs : Values Word .real [1,n])
    (i : Fin m) (j : Fin n) :
    dotValues (graphScalar (phaseBase rest)) .fp32 .fp32 [] lhs rhs (i,j,PUnit.unit) =
      store32 (FP.add .ieeeValue zero32
        (FP.mul .ieeeValue (lhs (i,0,PUnit.unit)).f32 (rhs (0,j,PUnit.unit)).f32)) := by
  simp [dotValues,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,store32,toFloat,zero32,List.finRange_succ]

theorem zero_accumulate_cast (x : FP.Value .fp32)
    (noNegativeZero : x.decode ≠ .finite Bool.true 0) :
    FP.add .ieeeValue zero32 x = FP.cast .fp32 .ieeeValue x := by
  have zeroDecoded : zero32.decode = .finite Bool.false 0 := by decide +kernel
  cases decoded : x.decode with
  | nan sign signal payload =>
    simp [FP.add,FP.cast,zeroDecoded,decoded]
  | infinity sign =>
    simp [FP.add,FP.cast,zeroDecoded,decoded]
  | finite sign magnitude =>
    cases sign
    · simp [FP.add,FP.cast,zeroDecoded,decoded]
      change FP.round .fp32 .ieeeValue (0+magnitude)
          (if (0:Rat)==0 && magnitude==0 && Bool.false==Bool.false then Bool.false else Bool.false) =
        FP.round .fp32 .ieeeValue magnitude Bool.false
      rw [zero_add]
      split <;> rfl
    · by_cases nonzero : magnitude=0
      · exact (noNegativeZero (nonzero ▸ decoded)).elim
      · simp [FP.add,FP.cast,zeroDecoded,decoded]
        change FP.round .fp32 .ieeeValue (0 + -magnitude)
            (if (0:Rat)==0 && magnitude==0 && Bool.false==Bool.true then Bool.false
             else FP.Config.ieeeValue.rounding == .towardNegative) =
          FP.round .fp32 .ieeeValue (-magnitude) Bool.true
        have nz : -magnitude≠0 := neg_ne_zero.mpr nonzero
        rw [zero_add]
        unfold FP.round
        simp only [beq_iff_eq,if_neg nz]

#axiomsClean zero_accumulate_cast
#axiomsClean nat_position
#axiomsClean int_position
#axiomsClean ordered_single_product
end
end VeriTile.Triton.FP.RopeLayout
