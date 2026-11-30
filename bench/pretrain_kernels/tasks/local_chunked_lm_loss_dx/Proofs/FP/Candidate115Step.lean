import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate115
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate115At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather_12") (r1 : 96 ≤ b "candidate_vadd_16") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate115 rows).surfaceBody "candidate_vadd_19" rows s t := by
  let next := runCandidate115 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate115 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate115 rest rows s⟩

theorem stepCandidate115 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate115.surfaceBody "candidate_vadd_19" 96 s t := by
  rw [←widthCandidate115_exact]
  exact stepCandidate115At rest b 96 s (fit "candidate_vgather_12" 96 (by decide)) (fit "candidate_vadd_16" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_19" 96 (by decide))

#axiomsClean stepCandidate115At
#axiomsClean stepCandidate115
end
end VeriTile.Triton.FP.ChunkedLM.DX
