import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.MatrixWords

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section

def AtClassOne (s : State Word) (r : RegionName) (rows : Nat) (val : Cell Word) : Prop :=
  ∀ i, i < rows → s.mem r (i*1024+1)=val

theorem first_of_zero_row {n : Nat} (h : 0<n) (v : Fin n → FP.Value .fp32)
    (zero : ∀ i, v i = zero32) : best h v = ⟨0,h⟩ := by
  unfold best
  apply foldl_fixed
  intro i inside
  simp only [zero]
  have notNaN : zero32.isNaN = Bool.false := by decide +kernel
  have noLess : FP.lt .ieeeValue zero32 zero32 = Bool.false := by decide +kernel
  simp only [notNaN, noLess, Bool.false_eq_true, if_false]

theorem zero_literal (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) (fp32Like : dtype ≠ .bf16) :
    (model rest).literal p dtype 0=store32 zero32 := by
  unfold model FA4MLA.model
  simp [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic,FA4MLA.elementary,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,elementary,fp32Like,zero32]

theorem gradient_arithmetic :
    FP.mul .ieeeValue one32 vocabSize=vocabSize ∧ FP.mul .ieeeValue vocabSize one32=vocabSize ∧
    vocabSize.neg.neg=vocabSize ∧ one32.neg.neg=one32 ∧
    FP.cast .fp32 .ieeeValue unit16=one32 ∧
    FP.add .ieeeValue one32 zero32=one32 := by
  decide +kernel

#axiomsClean first_of_zero_row
#axiomsClean zero_literal
#axiomsClean gradient_arithmetic
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
