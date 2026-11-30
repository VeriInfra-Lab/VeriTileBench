import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate39
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate39At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vexp_2") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsum_5") :
    ∃ t, WriteStep (model rest) b (widthCandidate39 rows).surfaceBody "candidate_vsum_5" rows s t := by
  let next := runCandidate39 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate39 rest rows s b r0 fit capacity⟩,
    frameCandidate39 rest rows s⟩

theorem stepCandidate39 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate39.surfaceBody "candidate_vsum_5" 96 s t := by
  rw [←widthCandidate39_exact]
  exact stepCandidate39At rest b 96 s (fit "candidate_vexp_2" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_5" 96 (by decide))

#axiomsClean stepCandidate39At
#axiomsClean stepCandidate39
end
end VeriTile.Triton.FP.ChunkedLM
