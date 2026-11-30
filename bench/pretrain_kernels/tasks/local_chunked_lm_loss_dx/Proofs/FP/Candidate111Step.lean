import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate111
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate111At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vscatter_add_2") (r1 : 96 ≤ b "candidate_vgather_11") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_17") :
    ∃ t, WriteStep (model rest) b (widthCandidate111 rows).surfaceBody "candidate_vadd_17" rows s t := by
  let next := runCandidate111 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate111 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate111 rest rows s⟩

theorem stepCandidate111 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate111.surfaceBody "candidate_vadd_17" 96 s t := by
  rw [←widthCandidate111_exact]
  exact stepCandidate111At rest b 96 s (fit "candidate_vscatter_add_2" 96 (by decide)) (fit "candidate_vgather_11" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_17" 96 (by decide))

#axiomsClean stepCandidate111At
#axiomsClean stepCandidate111
end
end VeriTile.Triton.FP.ChunkedLM.DX
