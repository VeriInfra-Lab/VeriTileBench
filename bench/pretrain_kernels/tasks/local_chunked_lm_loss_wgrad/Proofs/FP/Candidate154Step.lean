import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate154
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate154At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vneg_20") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vscatter_add_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate154 rows).surfaceBody "candidate_vscatter_add_3" rows s t := by
  let next := runCandidate154 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate154 rest rows s b r0 fit capacity⟩,
    frameCandidate154 rest rows s⟩

theorem stepCandidate154 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate154.surfaceBody "candidate_vscatter_add_3" 32 s t := by
  rw [←widthCandidate154_exact]
  exact stepCandidate154At rest b 32 s (fit "candidate_vneg_20" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_add_3" 32 (by decide))

#axiomsClean stepCandidate154At
#axiomsClean stepCandidate154
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
