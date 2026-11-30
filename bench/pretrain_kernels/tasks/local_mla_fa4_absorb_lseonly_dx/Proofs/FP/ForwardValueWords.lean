import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf dot_zero_literal model)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability activeCount countWord)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_triton_router_cast.SourceGraph.Graph (scalar values)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def weight (row lane : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (probability row lane)

def product (row lane : Fin 128) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight row lane)) (FP.cast .fp32 .ieeeValue keyLatent)

def sum {k : Nat} (p : Fin k → FP.Value .fp32) : FP.Value .fp32 :=
  (List.finRange k).foldl (fun a lane => FP.add .ieeeValue a (p lane)) zero32

def rowSum (row : Fin 128) : FP.Value .fp32 := sum (product row)

def rowWord (row : Fin 128) : FP.Value .bf16 := FP.cast .bf16 .ieeeValue (rowSum row)

private def terms {m k n : Nat} (left : Values Word .bf16 [m,k])
    (right : Values Word .bf16 [k,n]) (i : TileIndex [m,n]) (lane : Fin k) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1,lane,PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (right (lane,i.2.1,PUnit.unit)).bf)

private theorem ordered {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n]) (i : TileIndex [m,n]) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i =
      store32 (sum (terms left right i)) := by
  rcases i with ⟨r,c,⟨⟩⟩
  simp only [values, dot_zero_literal]
  exact foldl_words (List.finRange k) (terms left right (r,c,PUnit.unit)) zero32

private theorem cast_word (rest : Algebra Word) (v : FP.Value .fp32) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 (store32 v)) =
      bf (FP.cast .bf16 .ieeeValue v) := rfl

attribute [local irreducible] List.finRange sum values in
theorem dot {m n : Nat} (rest : Algebra Word) (row : Fin 128)
    (left : Values Word .bf16 [m,128]) (right : Values Word .bf16 [128,n]) (i : TileIndex [m,n])
    (weights : ∀ lane : Fin 128, left (i.1,lane,PUnit.unit) = store16 (weight row lane))
    (latent : ∀ lane : Fin 128, right (lane,i.2.1,PUnit.unit) = store16 keyLatent) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (rowWord row) := by
  have formula : terms left right i = product row := by
    funext lane
    dsimp only [terms, product]
    rw [weights lane, latent lane]
    rfl
  have ran := (ordered rest left right i).trans (congrArg (fun term => store32 (sum term)) formula)
  exact (congrArg (fun w => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 w)) ran).trans
    (cast_word rest (sum (product row)))

#axiomsClean dot

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueWords
