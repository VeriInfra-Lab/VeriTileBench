import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (nan32 foldl_fixed foldl_words)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 17000000
attribute [local irreducible] List.finRange TileShape.allIndices

def nan16 := FP.cast .bf16 .ieeeValue nan32

def weight16 (j : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (firstProbability j)

def FirstHeadRows (s : State Word) (r : RegionName) (n : Nat) (obs : Fin 128→Cell Word) : Prop :=
  ∀ (g : Fin n) (j : Fin 128), s.mem r (g.val*16384+j.val)=obs j

theorem heads_preserve {s t : State Word} {out r : RegionName} {size cap : Nat}
    {v : Fin 128 → Cell Word}
    (frame : ∀ (name : RegionName) off, name≠out ∨ size≤off → t.mem name off=s.mem name off)
    (different : r≠out) (known : FirstHeadRows s r cap v) :
    FirstHeadRows t r cap v := by
  intro g j
  exact (frame r _ (Or.inl different)).trans (known g j)

theorem probability_zero_product (j : Fin 128) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 j)) (FP.cast .fp32 .ieeeValue plus16)=zero32 := by
  unfold weight16 firstProbability
  split <;> decide +kernel

theorem nan_zero_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue nan16) (FP.cast .fp32 .ieeeValue plus16)=nan32 := by
  rw [show FP.cast .fp32 .ieeeValue nan16=nan32 from nan_propagation.2.2.2.2.1]
  rw [zero_ones.2.2.2.2.2.1]
  exact nan_propagation.1

theorem zero_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16) (FP.cast .fp32 .ieeeValue plus16)=zero32 := by
  decide +kernel

theorem uniform_dot {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n]) (i : TileIndex [m,n])
    (word sum : FP.Value .fp32)
    (all : ∀ l : Fin k, FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (i.1,l,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (l,i.2.1,PUnit.unit)).bf)=word)
    (accumulated : (List.finRange k).foldl (fun a _=>FP.add .ieeeValue a word) zero32=sum) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i))=bf (FP.cast .bf16 .ieeeValue sum) := by
  rcases i with ⟨row,col,⟨⟩⟩
  have v : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs (row,col,PUnit.unit)=store32 sum := by
    simp only [values,dot_zero_literal]
    let p (l : Fin k) := FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (row,l,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (l,col,PUnit.unit)).bf)
    have result := foldl_words (List.finRange k) p zero32
    have all' (l : Fin k) : p l=word := all l
    change (List.finRange k).foldl (fun acc l=>store32 (FP.add .ieeeValue acc.f32 (p l))) (store32 zero32)=_
    refine result.trans ?_
    simp only [all',accumulated]
  rw [v]
  rfl

theorem zero_accumulation (n : Nat) :
    (List.finRange n).foldl (fun acc _=>FP.add .ieeeValue acc zero32) zero32=zero32 :=
  foldl_fixed _ _ _ (fun _ _=>zero_ones.2.2.2.2.2.2.2)

theorem zero_result {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n]) (i : TileIndex [m,n])
    (all : ∀ l : Fin k, FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (i.1,l,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (l,i.2.1,PUnit.unit)).bf)=zero32) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i))=bf plus16 := by
  rw [uniform_dot rest lhs rhs i zero32 zero32 all (zero_accumulation k),nan_propagation.2.2.2.2.2]

theorem nan_result {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,k+1]) (rhs : Values Word .bf16 [k+1,n]) (i : TileIndex [m,n])
    (all : ∀ l : Fin (k+1), lhs (i.1,l,PUnit.unit)=store16 nan16)
    (weights : ∀ l : Fin (k+1), rhs (l,i.2.1,PUnit.unit)=store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i))=bf nan16 := by
  apply uniform_dot rest lhs rhs i nan32 nan32 _ (FA4MLA.Decode.constant_nan_denominator k)
  intro l
  rw [all,weights]
  exact nan_zero_product

#axiomsClean probability_zero_product
#axiomsClean nan_zero_product
#axiomsClean uniform_dot
#axiomsClean zero_result
#axiomsClean nan_result
end
end VeriTile.Triton.FP.NonAbsorbWideScore
