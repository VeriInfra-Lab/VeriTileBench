import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate149
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate149At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vneg_23") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vgather_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate149 rows).surfaceBody "candidate_vgather_14" rows s t := by
  let next := runCandidate149 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate149 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate149 rest rows s⟩

theorem stepCandidate149 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate149.surfaceBody "candidate_vgather_14" 32 s t := by
  rw [←widthCandidate149_exact]
  exact stepCandidate149At rest b 32 s (fit "candidate_vneg_23" 32768 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_14" 32 (by decide))

#axiomsClean stepCandidate149At
#axiomsClean stepCandidate149
end
end VeriTile.Triton.FP.ChunkedLM.DX
