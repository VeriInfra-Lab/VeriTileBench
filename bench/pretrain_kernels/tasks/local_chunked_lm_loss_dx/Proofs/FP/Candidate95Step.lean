import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate95
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate95At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vmul_15") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vsum_17") :
    ∃ t, WriteStep (model rest) b (widthCandidate95 rows).surfaceBody "candidate_vsum_17" 1 s t := by
  let next := runCandidate95 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate95 rest rows s b r0 fit capacity⟩,
    frameCandidate95 rest rows s⟩

theorem stepCandidate95 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate95.surfaceBody "candidate_vsum_17" 1 s t := by
  rw [←widthCandidate95_exact]
  exact stepCandidate95At rest b 1 s (fit "candidate_vmul_15" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_17" 1 (by decide))

#axiomsClean stepCandidate95At
#axiomsClean stepCandidate95
end
end VeriTile.Triton.FP.ChunkedLM.DX
