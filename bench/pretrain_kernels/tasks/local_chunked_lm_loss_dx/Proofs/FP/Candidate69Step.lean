import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate69
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate69At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_12") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vneg_13") :
    ∃ t, WriteStep (model rest) b (widthCandidate69 rows).surfaceBody "candidate_vneg_13" rows s t := by
  let next := runCandidate69 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate69 rest rows s b r0 fit capacity⟩,
    frameCandidate69 rest rows s⟩

theorem stepCandidate69 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate69.surfaceBody "candidate_vneg_13" 98304 s t := by
  rw [←widthCandidate69_exact]
  exact stepCandidate69At rest b 98304 s (fit "candidate_vneg_12" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_13" 98304 (by decide))

#axiomsClean stepCandidate69At
#axiomsClean stepCandidate69
end
end VeriTile.Triton.FP.ChunkedLM.DX
