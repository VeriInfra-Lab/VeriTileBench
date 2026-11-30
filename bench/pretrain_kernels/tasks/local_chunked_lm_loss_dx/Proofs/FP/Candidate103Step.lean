import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate103
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate103At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_16") (r1 : 96 ≤ b "candidate_vsum_16") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vdiv_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate103 rows).surfaceBody "candidate_vdiv_2" rows s t := by
  let next := runCandidate103 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate103 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate103 rest rows s⟩

theorem stepCandidate103 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate103.surfaceBody "candidate_vdiv_2" 96 s t := by
  rw [←widthCandidate103_exact]
  exact stepCandidate103At rest b 96 s (fit "candidate_vneg_16" 96 (by decide)) (fit "candidate_vsum_16" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vdiv_2" 96 (by decide))

#axiomsClean stepCandidate103At
#axiomsClean stepCandidate103
end
end VeriTile.Triton.FP.ChunkedLM.DX
