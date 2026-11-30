import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate144
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate144At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vmul_24") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vneg_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate144 rows).surfaceBody "candidate_vneg_22" rows s t := by
  let next := runCandidate144 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate144 rest rows s b r0 fit capacity⟩,
    frameCandidate144 rest rows s⟩

theorem stepCandidate144 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate144.surfaceBody "candidate_vneg_22" 32768 s t := by
  rw [←widthCandidate144_exact]
  exact stepCandidate144At rest b 32768 s (fit "candidate_vmul_24" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_22" 32768 (by decide))

#axiomsClean stepCandidate144At
#axiomsClean stepCandidate144
end
end VeriTile.Triton.FP.ChunkedLM.DX
