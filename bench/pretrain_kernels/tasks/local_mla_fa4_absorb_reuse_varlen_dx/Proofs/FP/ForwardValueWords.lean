import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf arithmetic dot_zero_literal)
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_varlen_dx.SegmentRowWords (probability)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive exact_narrow)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 40000000

def weight16 {n : Nat} (row lane : Fin n) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (probability row lane)

def accumulated {n : Nat} (row : Fin n) : FP.Value .fp32 :=
  (List.finRange n).foldl (fun total lane => FP.add .ieeeValue total
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 row lane))
      (FP.cast .fp32 .ieeeValue keyLatent))) zero32

def word {n : Nat} (row : Fin n) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (accumulated row)

theorem value {m k n : Nat} (rest : Algebra Word) (p : Values Word .bf16 [m, k])
    (v : Values Word .bf16 [k, n]) (i : TileIndex [m, n]) (row : Fin k)
    (prob : ∀ lane : Fin k, (p (i.1, lane, PUnit.unit)).bf = weight16 row lane)
    (latent : ∀ lane : Fin k, (v (lane, i.2.1, PUnit.unit)).bf = keyLatent) :
    Cell.mk .bf16 ((backend rest).cast none .fp32 .bf16
      (values (scalar (arithmetic (primitive rest))) .bf16 .bf16 [] p v i)) = bf (word row) := by
  have exact_dot :
      values (scalar (arithmetic (primitive rest))) .bf16 .bf16 [] p v i =
        store32 (accumulated row) := by
    rcases i with ⟨r, c, ⟨⟩⟩
    simp only [values, dot_zero_literal]
    let term (lane : Fin k) := FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (p (r, lane, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (v (lane, c, PUnit.unit)).bf)
    exact (foldl_words (List.finRange k) term zero32).trans (by
      simp only [term, prob, latent, accumulated])
  rw [exact_dot]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest none (accumulated row))

#axiomsClean value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardValueWords
