import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate14
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (reduceIndex)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired14 (rest : Algebra Word) (s t : State Word)
    (inputs : ∀ j, j<196608 → s.mem "input0" j=t.mem "input0" j) :
    Paired8 "vsum_1" "candidate_vsum_1"
      (runOriginal14 rest 2048 s).val (runCandidate14 rest 2048 t).val := by
  intro b r i
  have old := old8_coordinates b r i
  have new := new8_coordinates b r i
  simp only [runOriginal14,runCandidate14]
  rw [PointwiseScratch.dense_at 2048 "vsum_1" _ _ _ (old8 b r i).isLt,
      PointwiseScratch.dense_at 2048 "candidate_vsum_1" _ _ _ (new8 b r i).isLt]
  simp only [sumWords,reduceIndex,TileShape.insertAxisIndex,Fin.val_mk,old.1,old.2.1,old.2.2,
    new.1,new.2.1,new.2.2]
  have laneFits : ∀ h : Fin 12, b.val*98304+h.val*8192+r.val*64+i.val+40<196608 := by
    intro h
    have hb := b.isLt
    have hh := h.isLt
    have hr := r.isLt
    have hi := i.isLt
    omega
  have matched : ∀ h : Fin 12, s.mem "input0" (b.val*98304+h.val*8192+r.val*64+i.val+40)=
      t.mem "input0" (b.val*98304+h.val*8192+r.val*64+i.val+40) :=
    fun h=>inputs _ (laneFits h)
  simp only [matched]

#axiomsClean paired14
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
