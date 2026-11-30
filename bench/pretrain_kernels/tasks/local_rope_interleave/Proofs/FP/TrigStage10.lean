import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage10
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage8
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer10
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false


theorem original10_exact : original10=Forward.original10 := rfl

theorem trigSin_words (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word)
    (p : Fin 128) (h : Fin 64) (high odd : Bool)
    (insideA : oldPhaseAddr p h high<rowsA) (insideB : newPhaseAddr p h odd<rowsB)
    (agree : AllProductsAgree s t) :
    (Forward.runOriginal10 rest rowsA s).val.mem "vsin" (oldPhaseAddr p h high) =
      (runCandidate9 rest rowsB t).val.mem "candidate_vsin" (newPhaseAddr p h odd) := by
  simp only [Forward.runOriginal10,runCandidate9]
  rw [PointwiseScratch.dense_at rowsA "vsin" _ _ _ insideA,
    PointwiseScratch.dense_at rowsB "candidate_vsin" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  rw [phaseIdentity _ (oldPhase_bound p h high),interleavedPhaseInput,agree p h high]

#axiomsClean trigSin_words

end
end VeriTile.Triton.FP.RopeLayout.Interleave
