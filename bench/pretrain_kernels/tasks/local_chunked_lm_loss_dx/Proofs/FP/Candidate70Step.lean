import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate70
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate70At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_10") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vscatter_add_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate70 rows).surfaceBody "candidate_vscatter_add_1" rows s t := by
  let next := runCandidate70 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate70 rest rows s b r0 fit capacity⟩,
    frameCandidate70 rest rows s⟩

theorem stepCandidate70 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate70.surfaceBody "candidate_vscatter_add_1" 96 s t := by
  rw [←widthCandidate70_exact]
  exact stepCandidate70At rest b 96 s (fit "candidate_vneg_10" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_add_1" 96 (by decide))

#axiomsClean stepCandidate70At
#axiomsClean stepCandidate70
end
end VeriTile.Triton.FP.ChunkedLM.DX
