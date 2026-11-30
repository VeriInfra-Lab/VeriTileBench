import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate24
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate24At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vexp_1") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsum_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate24 rows).surfaceBody "candidate_vsum_3" rows s t := by
  let next := runCandidate24 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate24 rest rows s b r0 fit capacity⟩,
    frameCandidate24 rest rows s⟩

theorem stepCandidate24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate24.surfaceBody "candidate_vsum_3" 96 s t := by
  rw [←widthCandidate24_exact]
  exact stepCandidate24At rest b 96 s (fit "candidate_vexp_1" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_3" 96 (by decide))

#axiomsClean stepCandidate24At
#axiomsClean stepCandidate24
end
end VeriTile.Triton.FP.ChunkedLM
