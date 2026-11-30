import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardScoreWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic sparse_dot_fp32 scoreWord)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_fwd.ScoreWitness (absorbed keyLatent)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

def queryWord (active : Bool) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (if active then absorbed else plus16)

abbrev keyWord := FP.cast .fp32 .ieeeValue keyLatent

theorem latent_product (active : Bool) :
    FP.mul .ieeeValue (queryWord active) keyWord = if active then scoreWord else zero32 := by
  cases active <;> decide +kernel

theorem latent_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (queries : Values Word .real [m, k]) (keys : Values Word .real [k, n])
    (i : TileIndex [m, n])
    (q : ∀ l : Fin k, (queries (i.1, l, PUnit.unit)).f32 = queryWord (decide (l.val = 0)))
    (key : ∀ l : Fin k, (keys (l, i.2.1, PUnit.unit)).f32 = keyWord) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] queries keys i = store32 scoreWord := by
  apply sparse_dot_fp32 rest positive queries keys i scoreWord
  · rw [q, key]
    exact latent_product Bool.true
  · intro l other
    rw [q, key, decide_eq_false other]
    exact latent_product Bool.false
  · decide +kernel
  · decide +kernel

theorem rotary_score {m k n : Nat} (rest : Algebra Word)
    (queries : Values Word .real [m, k]) (keys : Values Word .real [k, n])
    (i : TileIndex [m, n])
    (q : ∀ l : Fin k, IsZero (queries (i.1, l, PUnit.unit)).f32)
    (key : ∀ l : Fin k, IsZero (keys (l, i.2.1, PUnit.unit)).f32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] queries keys i = store32 zero32 :=
  local_mla_fa4_absorb_varlen_dx.GradientZeroWords.dot rest queries keys i
    (fun l => fp32_product (q l) (key l))

theorem add_scores : FP.add .ieeeValue zero32 scoreWord = scoreWord := by decide +kernel

#axiomsClean latent_product
#axiomsClean latent_score
#axiomsClean rotary_score
#axiomsClean add_scores

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardScoreWords
