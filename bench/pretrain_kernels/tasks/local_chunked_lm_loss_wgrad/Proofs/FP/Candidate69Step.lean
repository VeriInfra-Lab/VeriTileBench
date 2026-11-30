import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate69
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate69At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_12") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsum_15") :
    ∃ t, WriteStep (model rest) b (widthCandidate69 rows).surfaceBody "candidate_vsum_15" rows s t := by
  let next := runCandidate69 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate69 rest rows s b r0 fit capacity⟩,
    frameCandidate69 rest rows s⟩

theorem stepCandidate69 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate69.surfaceBody "candidate_vsum_15" 96 s t := by
  rw [←widthCandidate69_exact]
  exact stepCandidate69At rest b 96 s (fit "candidate_vneg_12" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_15" 96 (by decide))

#axiomsClean stepCandidate69At
#axiomsClean stepCandidate69
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
