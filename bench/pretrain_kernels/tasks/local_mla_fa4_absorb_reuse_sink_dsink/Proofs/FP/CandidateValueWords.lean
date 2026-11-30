import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf model arithmetic dot_zero_literal)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateRowWords (probability)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices

def term (row lane : Fin 128) : FP.Value .fp32 :=
  let rounded := FP.cast .bf16 .ieeeValue (probability row lane.castSucc)
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue rounded) (FP.cast .fp32 .ieeeValue keyLatent)

/-- Word written by the latent value dot. The sink lane is omitted by the
    registered narrowing step, so only the 128 sequence lanes are accumulated. -/
def value (row : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue
    ((List.finRange 128).foldl (fun acc lane => FP.add .ieeeValue acc (term row lane)) zero32)

theorem dot_word {m n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m, 128]) (right : Values Word .bf16 [128, n])
    (i : TileIndex [m, n]) (row : Fin 128)
    (probabilities : ∀ lane : Fin 128, left (i.1, lane, PUnit.unit) =
      store16 (FP.cast .bf16 .ieeeValue (probability row lane.castSucc)))
    (latent : ∀ lane : Fin 128, right (lane, i.2.1, PUnit.unit) = store16 keyLatent) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (value row) := by
  rcases i with ⟨r, col, ⟨⟩⟩
  let contribution (lane : Fin 128) :=
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (r, lane, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (lane, col, PUnit.unit)).bf)
  have same (lane : Fin 128) : contribution lane = term row lane := by
    dsimp only [contribution]
    rw [probabilities lane, latent lane]
    rfl
  have folded :
      values (scalar (arithmetic rest)) .bf16 .bf16 [] left right (r, col, PUnit.unit) =
        store32 ((List.finRange 128).foldl (fun acc lane => FP.add .ieeeValue acc (term row lane)) zero32) := by
    simp only [values, dot_zero_literal]
    change (List.finRange 128).foldl (fun acc lane => store32 (FP.add .ieeeValue acc.f32 (contribution lane)))
      (store32 zero32) = _
    exact (foldl_words (List.finRange 128) contribution zero32).trans (by simp only [same])
  rw [folded]
  rfl

#axiomsClean dot_word

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueWords
