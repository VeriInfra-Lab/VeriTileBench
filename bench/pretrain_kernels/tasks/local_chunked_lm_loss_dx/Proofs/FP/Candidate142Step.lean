import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate142
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate142At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vneg_21") (r1 : 32 ≤ b "candidate_vsum_19") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vdiv_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate142 rows).surfaceBody "candidate_vdiv_3" rows s t := by
  let next := runCandidate142 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate142 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate142 rest rows s⟩

theorem stepCandidate142 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate142.surfaceBody "candidate_vdiv_3" 32 s t := by
  rw [←widthCandidate142_exact]
  exact stepCandidate142At rest b 32 s (fit "candidate_vneg_21" 32 (by decide)) (fit "candidate_vsum_19" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vdiv_3" 32 (by decide))

#axiomsClean stepCandidate142At
#axiomsClean stepCandidate142
end
end VeriTile.Triton.FP.ChunkedLM.DX
