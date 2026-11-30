import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate43
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate43At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vsub_7") (r1 : 96 ≤ b "candidate_vlog_2") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate43 rows).surfaceBody "candidate_vsub_8" rows s t := by
  let next := runCandidate43 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate43 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate43 rest rows s⟩

theorem stepCandidate43 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate43.surfaceBody "candidate_vsub_8" 96 s t := by
  rw [←widthCandidate43_exact]
  exact stepCandidate43At rest b 96 s (fit "candidate_vsub_7" 96 (by decide)) (fit "candidate_vlog_2" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_8" 96 (by decide))

#axiomsClean stepCandidate43At
#axiomsClean stepCandidate43
end
end VeriTile.Triton.FP.ChunkedLM
