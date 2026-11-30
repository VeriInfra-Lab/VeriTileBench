import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate14
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate14At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vsub_2") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vneg") :
    ∃ t, WriteStep (model rest) b (widthCandidate14 rows).surfaceBody "candidate_vneg" rows s t := by
  let next := runCandidate14 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate14 rest rows s b r0 fit capacity⟩,
    frameCandidate14 rest rows s⟩

theorem stepCandidate14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate14.surfaceBody "candidate_vneg" 96 s t := by
  rw [←widthCandidate14_exact]
  exact stepCandidate14At rest b 96 s (fit "candidate_vsub_2" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vneg" 96 (by decide))

#axiomsClean stepCandidate14At
#axiomsClean stepCandidate14
end
end VeriTile.Triton.FP.ChunkedLM
