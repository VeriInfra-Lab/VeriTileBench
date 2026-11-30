import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage8
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer9
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

theorem candidate8_exact : candidate8=Forward.candidate8 := rfl

theorem original9_exact : original9=Forward.original9 := rfl

theorem trigCosScale_words (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word)
    (p : Fin 128) (h : Fin 64) (high odd : Bool)
    (insideA : oldPhaseAddr p h high<rowsA) (insideB : newPhaseAddr p h odd<rowsB)
    (agree : FlatPhaseAgree "vcos" "candidate_vcos" s t) :
    (Forward.runOriginal9 rest rowsA s).val.mem "vmul_3" (oldPhaseAddr p h high) =
      (Forward.runCandidate8 rest rowsB t).val.mem "candidate_vmul_3" (newPhaseAddr p h odd) := by
  simp only [Forward.runOriginal9,Forward.runCandidate8]
  rw [PointwiseScratch.dense_at rowsA "vmul_3" _ _ _ insideA,
    PointwiseScratch.dense_at rowsB "candidate_vmul_3" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  rw [phaseIdentity _ (oldPhase_bound p h high),phaseIdentity _ (newPhase_bound p h odd),agree p h high odd]

#axiomsClean trigCosScale_words

end
end VeriTile.Triton.FP.RopeLayout.Interleave
