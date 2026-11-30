import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate33
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate33At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vscatter_add") (r1 : 96 ≤ b "candidate_vgather_5") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_5") :
    ∃ t, WriteStep (model rest) b (widthCandidate33 rows).surfaceBody "candidate_vadd_5" rows s t := by
  let next := runCandidate33 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate33 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate33 rest rows s⟩

theorem stepCandidate33 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate33.surfaceBody "candidate_vadd_5" 96 s t := by
  rw [←widthCandidate33_exact]
  exact stepCandidate33At rest b 96 s (fit "candidate_vscatter_add" 96 (by decide)) (fit "candidate_vgather_5" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_5" 96 (by decide))

#axiomsClean stepCandidate33At
#axiomsClean stepCandidate33
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
