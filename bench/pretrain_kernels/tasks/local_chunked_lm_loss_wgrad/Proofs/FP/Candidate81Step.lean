import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate81
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate81At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter_3") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vto_copy_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate81 rows).surfaceBody "candidate_vto_copy_11" rows s t := by
  let next := runCandidate81 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate81 rest rows s b r0 fit capacity⟩,
    frameCandidate81 rest rows s⟩

theorem stepCandidate81 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate81.surfaceBody "candidate_vto_copy_11" 98304 s t := by
  rw [←widthCandidate81_exact]
  exact stepCandidate81At rest b 98304 s (fit "candidate_vscatter_3" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_11" 98304 (by decide))

#axiomsClean stepCandidate81At
#axiomsClean stepCandidate81
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
