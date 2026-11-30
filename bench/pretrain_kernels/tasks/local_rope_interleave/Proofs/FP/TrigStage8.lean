import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Angles
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConsumer8
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

theorem original8_exact : original8=Forward.original8 := rfl

theorem phaseIdentity (j : Nat) (inside : j<16384) :
    j/128%128*128+j%128=j := by omega

theorem interleavedPhaseInput (p : Fin 128) (h : Fin 64) (odd : Bool) :
    let n := newPhaseAddr p h odd
    n/128%128*64+((n/128%128*128+n%128)/2)%64=p.val*64+h.val := by
  dsimp only
  rw [phaseIdentity _ (newPhase_bound p h odd), (newPhase_row p h odd).1]
  have hp := p.isLt
  have hh := h.isLt
  cases odd <;> simp [newPhaseAddr] <;> omega

theorem cos_phase_words (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word)
    (p : Fin 128) (h : Fin 64) (high odd : Bool)
    (insideA : oldPhaseAddr p h high<rowsA) (insideB : newPhaseAddr p h odd<rowsB)
    (agree : AllProductsAgree s t) :
    (Forward.runOriginal8 rest rowsA s).val.mem "vcos" (oldPhaseAddr p h high) =
      (runCandidate7 rest rowsB t).val.mem "candidate_vcos" (newPhaseAddr p h odd) := by
  simp only [Forward.runOriginal8,runCandidate7]
  rw [PointwiseScratch.dense_at rowsA "vcos" _ _ _ insideA,
    PointwiseScratch.dense_at rowsB "candidate_vcos" _ _ _ insideB]
  simp only [Fin.val_mk, Prod.fst]
  rw [phaseIdentity _ (oldPhase_bound p h high),interleavedPhaseInput,agree p h high]

#axiomsClean cos_phase_words
end
end VeriTile.Triton.FP.RopeLayout.Interleave
