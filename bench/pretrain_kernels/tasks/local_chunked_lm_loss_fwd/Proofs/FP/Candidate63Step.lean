import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate63
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate63At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vadd_3") (fit : rows ≤ 1) (capacity : 1 ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthCandidate63 rows).surfaceBody "out" 1 s t := by
  let next := runCandidate63 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate63 rest rows s b r0 fit capacity⟩,
    frameCandidate63 rest rows s⟩

theorem stepCandidate63 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate63.surfaceBody "out" 1 s t := by
  rw [←widthCandidate63_exact]
  exact stepCandidate63At rest b 1 s (fit "candidate_vadd_3" 1 (by decide)) (Nat.le_refl _) (fit "out" 1 (by decide))

#axiomsClean stepCandidate63At
#axiomsClean stepCandidate63
end
end VeriTile.Triton.FP.ChunkedLM
