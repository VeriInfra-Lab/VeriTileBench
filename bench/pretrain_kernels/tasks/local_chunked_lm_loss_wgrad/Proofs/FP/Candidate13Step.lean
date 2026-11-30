import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate13
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate13At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather_4") (r1 : 96 ≤ b "candidate_vmax_5_value") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_13") :
    ∃ t, WriteStep (model rest) b (widthCandidate13 rows).surfaceBody "candidate_vsub_13" rows s t := by
  let next := runCandidate13 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate13 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate13 rest rows s⟩

theorem stepCandidate13 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate13.surfaceBody "candidate_vsub_13" 96 s t := by
  rw [←widthCandidate13_exact]
  exact stepCandidate13At rest b 96 s (fit "candidate_vgather_4" 96 (by decide)) (fit "candidate_vmax_5_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_13" 96 (by decide))

#axiomsClean stepCandidate13At
#axiomsClean stepCandidate13
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
