import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate93
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate93At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vsub_22") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vneg_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate93 rows).surfaceBody "candidate_vneg_14" rows s t := by
  let next := runCandidate93 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate93 rest rows s b r0 fit capacity⟩,
    frameCandidate93 rest rows s⟩

theorem stepCandidate93 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate93.surfaceBody "candidate_vneg_14" 96 s t := by
  rw [←widthCandidate93_exact]
  exact stepCandidate93At rest b 96 s (fit "candidate_vsub_22" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_14" 96 (by decide))

#axiomsClean stepCandidate93At
#axiomsClean stepCandidate93
end
end VeriTile.Triton.FP.ChunkedLM.DX
