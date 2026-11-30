import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate140
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate140At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vmul_20") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vsum_20") :
    ∃ t, WriteStep (model rest) b (widthCandidate140 rows).surfaceBody "candidate_vsum_20" 1 s t := by
  let next := runCandidate140 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate140 rest rows s b r0 fit capacity⟩,
    frameCandidate140 rest rows s⟩

theorem stepCandidate140 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate140.surfaceBody "candidate_vsum_20" 1 s t := by
  rw [←widthCandidate140_exact]
  exact stepCandidate140At rest b 1 s (fit "candidate_vmul_20" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_20" 1 (by decide))

#axiomsClean stepCandidate140At
#axiomsClean stepCandidate140
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
