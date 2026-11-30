import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate68
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate68At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_11") (r1 : 96 ≤ b "candidate_vsum_15") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_10") :
    ∃ t, WriteStep (model rest) b (widthCandidate68 rows).surfaceBody "candidate_vadd_10" rows s t := by
  let next := runCandidate68 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate68 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate68 rest rows s⟩

theorem stepCandidate68 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate68.surfaceBody "candidate_vadd_10" 96 s t := by
  rw [←widthCandidate68_exact]
  exact stepCandidate68At rest b 96 s (fit "candidate_vneg_11" 96 (by decide)) (fit "candidate_vsum_15" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_10" 96 (by decide))

#axiomsClean stepCandidate68At
#axiomsClean stepCandidate68
end
end VeriTile.Triton.FP.ChunkedLM.DX
