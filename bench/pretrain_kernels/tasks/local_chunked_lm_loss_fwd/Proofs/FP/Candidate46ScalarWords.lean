import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate46
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_candidate46 (rest : Algebra Word) (s : State Word)
    (source : Filled s "candidate_vmul_3" 96 (f32 logVocab)) :
    (runCandidate46 rest 1 s).val.mem "candidate_vsum_6" 0=f32 chunk96 := by
  simp only [runCandidate46]
  refine (State.scatter_readback (shape:=[1]) "candidate_vsum_6" (fun _=>0) _ _
    ((0:Fin 1),PUnit.unit) (fun _ _ _=>Subsingleton.elim _ _)).trans ?_
  let values : Values Word .real [1,96] :=
    fun tile => (s.mem "candidate_vmul_3" tile.2.1.val).read .real
  have seen (j : Fin 96) : values (0,j,PUnit.unit)=store32 logVocab := by
    change (s.mem "candidate_vmul_3" j.val).read .real=_
    rw [source _ j.isLt,read_f32]
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).reduceSum (some .fp32) 1 Bool.false values (0,PUnit.unit)))=_
  rw [uniform_losses rest values seen,sum96]
  rfl

#axiomsClean observe_candidate46
end
end VeriTile.Triton.FP.ChunkedLM
