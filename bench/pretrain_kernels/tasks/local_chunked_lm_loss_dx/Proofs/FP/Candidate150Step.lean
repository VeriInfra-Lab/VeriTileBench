import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate150
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate150At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vscatter_add_3") (r1 : 32 ≤ b "candidate_vgather_14") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vadd_23") :
    ∃ t, WriteStep (model rest) b (widthCandidate150 rows).surfaceBody "candidate_vadd_23" rows s t := by
  let next := runCandidate150 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate150 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate150 rest rows s⟩

theorem stepCandidate150 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate150.surfaceBody "candidate_vadd_23" 32 s t := by
  rw [←widthCandidate150_exact]
  exact stepCandidate150At rest b 32 s (fit "candidate_vscatter_add_3" 32 (by decide)) (fit "candidate_vgather_14" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_23" 32 (by decide))

#axiomsClean stepCandidate150At
#axiomsClean stepCandidate150
end
end VeriTile.Triton.FP.ChunkedLM.DX
