import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate45
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate45At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_2") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmul_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate45 rows).surfaceBody "candidate_vmul_3" rows s t := by
  let next := runCandidate45 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate45 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate45 rest rows s⟩

theorem stepCandidate45 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate45.surfaceBody "candidate_vmul_3" 96 s t := by
  rw [←widthCandidate45_exact]
  exact stepCandidate45At rest b 96 s (fit "candidate_vneg_2" 96 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_3" 96 (by decide))

#axiomsClean stepCandidate45At
#axiomsClean stepCandidate45
end
end VeriTile.Triton.FP.ChunkedLM
