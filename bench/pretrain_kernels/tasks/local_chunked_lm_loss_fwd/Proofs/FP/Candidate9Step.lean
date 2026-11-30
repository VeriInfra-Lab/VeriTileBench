import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate9
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate9At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vexp") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsum_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate9 rows).surfaceBody "candidate_vsum_1" rows s t := by
  let next := runCandidate9 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate9 rest rows s b r0 fit capacity⟩,
    frameCandidate9 rest rows s⟩

theorem stepCandidate9 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate9.surfaceBody "candidate_vsum_1" 96 s t := by
  rw [←widthCandidate9_exact]
  exact stepCandidate9At rest b 96 s (fit "candidate_vexp" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_1" 96 (by decide))

#axiomsClean stepCandidate9At
#axiomsClean stepCandidate9
end
end VeriTile.Triton.FP.ChunkedLM
