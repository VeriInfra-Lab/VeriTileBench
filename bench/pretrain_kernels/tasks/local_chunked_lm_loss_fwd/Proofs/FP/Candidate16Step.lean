import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate16
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate16At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vmul_1") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vsum_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate16 rows).surfaceBody "candidate_vsum_2" 1 s t := by
  let next := runCandidate16 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate16 rest rows s b r0 fit capacity⟩,
    frameCandidate16 rest rows s⟩

theorem stepCandidate16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate16.surfaceBody "candidate_vsum_2" 1 s t := by
  rw [←widthCandidate16_exact]
  exact stepCandidate16At rest b 1 s (fit "candidate_vmul_1" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_2" 1 (by decide))

#axiomsClean stepCandidate16At
#axiomsClean stepCandidate16
end
end VeriTile.Triton.FP.ChunkedLM
