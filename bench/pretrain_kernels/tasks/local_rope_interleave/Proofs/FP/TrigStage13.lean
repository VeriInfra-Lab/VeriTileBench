import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigStage8
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer13
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

set_option linter.unusedSimpArgs false

theorem candidate12_exact : candidate12=Forward.candidate12 := rfl

theorem original13_exact : original13=Forward.original13 := rfl

theorem trigSinCast_words (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word)
    (p : Fin 128) (h : Fin 64) (high odd : Bool)
    (insideA : oldPhaseAddr p h high<rowsA) (insideB : newPhaseAddr p h odd<rowsB)
    (agree : FlatPhaseAgree "vmul_4" "candidate_vmul_4" s t) :
    (Forward.runOriginal13 rest rowsA s).val.mem "vto_copy_4" (oldPhaseAddr p h high) =
      (Forward.runCandidate12 rest rowsB t).val.mem "candidate_vto_copy_3" (newPhaseAddr p h odd) := by
  simp only [Forward.runOriginal13,Forward.runCandidate12]
  rw [PointwiseScratch.dense_at rowsA "vto_copy_4" _ _ _ insideA,
    PointwiseScratch.dense_at rowsB "candidate_vto_copy_3" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  rw [phaseIdentity _ (oldPhase_bound p h high),phaseIdentity _ (newPhase_bound p h odd),agree p h high odd]

#axiomsClean trigSinCast_words

end
end VeriTile.Triton.FP.RopeLayout.Interleave
