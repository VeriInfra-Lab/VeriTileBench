import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardPack
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.SignedQueryDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product fp32_accumulate)
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head32 read32)
open local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxHeartbeats 4000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem fold_zeros {ι : Type} (p : ι → FP.Value .fp32) (terms : ∀ j, IsZero (p j))
    (xs : List ι) : xs.foldl (fun acc j => FP.add .ieeeValue acc (p j)) zero32 = zero32 := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    have first : FP.add .ieeeValue zero32 (p j) = zero32 := fp32_accumulate (terms j)
    simpa only [List.foldl_cons, first] using ih

theorem dot {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .real [m,k]) (rhs : Values Word .real [k,n]) (i : TileIndex [m,n])
    (terms : ∀ lane : Fin k, IsZero
      (FP.mul .ieeeValue (lhs (i.1,lane,PUnit.unit)).f32 (rhs (lane,i.2.1,PUnit.unit)).f32)) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i = store32 zero32 := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values,dot_zero_literal]
  let product (j : Fin k) :=
    FP.mul .ieeeValue (lhs (row,j,PUnit.unit)).f32 (rhs (j,col,PUnit.unit)).f32
  exact (foldl_words (List.finRange k) product zero32).trans
    (congrArg store32 (fold_zeros product terms (List.finRange k)))

theorem term {s : State Word} {left right : RegionName} {l r : Nat}
    (grad : MemoryAs s left 131072 (fun _ => fp zero32))
    (key : Head32 s right 196608 Bool.false) (leftFit : l < 131072) (rightFit : r < 196608) :
    IsZero (FP.mul .ieeeValue ((s.mem left l).read .real).f32 ((s.mem right r).read .real).f32) := by
  have read := read32 key rightFit (rfl : r % 192 = r % 192)
  rw [grad _ leftFit, read_fp]
  change IsZero (FP.mul .ieeeValue zero32 ((s.mem right r).read .real).f32)
  by_cases first : r % 192 = 0
  · rw [if_pos first] at read
    rw [read]
    exact ⟨Bool.false, by decide +kernel⟩
  · rw [if_neg first] at read
    exact fp32_product ⟨Bool.false,rfl⟩ read

#axiomsClean dot
#axiomsClean term
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.SignedQueryDot
