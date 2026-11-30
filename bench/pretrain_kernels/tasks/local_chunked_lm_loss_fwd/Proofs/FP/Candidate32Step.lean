import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate32
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate32At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vadd") (r1 : 1 ≤ b "candidate_vsum_4") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vadd_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate32 rows).surfaceBody "candidate_vadd_1" 1 s t := by
  let next := runCandidate32 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate32 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate32 rest rows s⟩

theorem stepCandidate32 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate32.surfaceBody "candidate_vadd_1" 1 s t := by
  rw [←widthCandidate32_exact]
  exact stepCandidate32At rest b 1 s (fit "candidate_vadd" 1 (by decide)) (fit "candidate_vsum_4" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_1" 1 (by decide))

#axiomsClean stepCandidate32At
#axiomsClean stepCandidate32
end
end VeriTile.Triton.FP.ChunkedLM
