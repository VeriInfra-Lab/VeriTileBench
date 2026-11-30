import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Sums
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Rows
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceIndex reduceMax reduceSum)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

def bf (v : FP.Value .bf16) : Cell Word := Cell.mk .bf16 (store16 v)
def f32 (v : FP.Value .fp32) : Cell Word := Cell.mk .real (store32 v)
def signed (v : Int) : Cell Word := Cell.mk .int v
def pred (v : Bool) : Cell Word := Cell.mk .bool v

def Filled (s : State Word) (r : RegionName) (n : Nat) (value : Cell Word) : Prop :=
  ∀ i, i<n → s.mem r i=value

def Entire (s : State Word) (r : RegionName) (value : Cell Word) : Prop :=
  ∀ i, s.mem r i=value

theorem read_bf (value : FP.Value .bf16) : (bf value).read .bf16=store16 value := rfl
theorem read_f32 (value : FP.Value .fp32) : (f32 value).read .real=store32 value := rfl
theorem read_signed (value : Int) : (signed value).read .int=value := rfl
theorem read_pred (value : Bool) : (pred value).read .bool=value := rfl

def negativeLog : FP.Value .fp32 := logVocab.neg

theorem entries :
    FP.cast .fp32 .ieeeValue plus16=zero32 ∧ FP.cast .bf16 .ieeeValue zero32=plus16 ∧
    FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue scaleWord)=plus16 ∧
    FP.lt .ieeeValue selectionWord one32=Bool.true ∧
    FP.sub .ieeeValue zero32 zero32=zero32 ∧
    FP.sub .ieeeValue zero32 logVocab=negativeLog ∧
    negativeLog.neg=logVocab ∧ FP.mul .ieeeValue logVocab one32=logVocab := by
  decide +kernel

theorem scale_literal (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) :
    (model rest).literal p dtype 0.05=store32 scaleWord := by
  unfold model FA4MLA.model
  simp [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic,FA4MLA.elementary,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,elementary]
  norm_num

theorem select_literal (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) :
    (model rest).literal p dtype 0.3=store32 selectionWord := by
  unfold model FA4MLA.model
  simp [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic,FA4MLA.elementary,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,elementary]
  norm_num

theorem one_literal (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) :
    (model rest).literal p dtype 1=store32 one32 := by
  unfold model FA4MLA.model
  simp [VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic,FA4MLA.elementary,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,elementary]
  norm_num

theorem vocabulary_max {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,1024])
    (r : Fin rows) (allZero : ∀ j : Fin 1024, src (r,j,PUnit.unit)=store32 zero32) :
    (model rest).reduceMax (some .fp32) 1 Bool.false src (r,PUnit.unit)=store32 zero32 := by
  change store32 ((List.finRange 1024).foldl (fun a j =>
    FP.MaximumExact.maximumValue a (src (r,j,PUnit.unit)).f32) negativeInfinity)=_
  simp only [allZero,store32]
  exact congrArg store32 (FA4MLA.Decode.constant_row_maximum 1023 zero32
    (by decide +kernel) (by decide +kernel))

theorem vocabulary_sum {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,1024])
    (r : Fin rows) (allOne : ∀ j : Fin 1024, src (r,j,PUnit.unit)=store32 one32) :
    (model rest).reduceSum (some .fp32) 1 Bool.false src (r,PUnit.unit)=store32 vocabSize := by
  change store32 ((List.finRange 1024).foldl (fun a j=>FP.add .ieeeValue a
    (src (r,j,PUnit.unit)).f32) zero32)=_
  simp only [allOne,store32]
  exact congrArg store32 vocab_denominator

theorem uniform_losses {n : Nat} (rest : Algebra Word) (src : Values Word .real [1,n])
    (allLoss : ∀ j : Fin n, src (0,j,PUnit.unit)=store32 logVocab) :
    (model rest).reduceSum (some .fp32) 1 Bool.false src (0,PUnit.unit)=store32 (repeatedSum logVocab n zero32) := by
  change store32 ((List.finRange n).foldl (fun a j=>FP.add .ieeeValue a (src (0,j,PUnit.unit)).f32) zero32)=_
  simp only [allLoss,store32,fold_constant,List.length_finRange]

#axiomsClean read_bf
#axiomsClean read_f32
#axiomsClean read_signed
#axiomsClean read_pred
#axiomsClean entries
#axiomsClean scale_literal
#axiomsClean select_literal
#axiomsClean one_literal
#axiomsClean vocabulary_max
#axiomsClean vocabulary_sum
#axiomsClean uniform_losses
end
end VeriTile.Triton.FP.ChunkedLM
