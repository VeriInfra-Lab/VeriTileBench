import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate121
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate121At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vadd_20") (r1 : 96 ≤ b "candidate_vmax_7_index") (r2 : 96 ≤ b "candidate_vadd_19") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vscatter_5") :
    ∃ t, WriteStep (model rest) b (widthCandidate121 rows).surfaceBody "candidate_vscatter_5" rows s t := by
  let next := runCandidate121 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate121 rest rows s b r0 r1 r2 fit capacity⟩,
    frameCandidate121 rest rows s⟩

theorem stepCandidate121 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate121.surfaceBody "candidate_vscatter_5" 98304 s t := by
  rw [←widthCandidate121_exact]
  exact stepCandidate121At rest b 98304 s (fit "candidate_vadd_20" 98304 (by decide)) (fit "candidate_vmax_7_index" 96 (by decide)) (fit "candidate_vadd_19" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_5" 98304 (by decide))

#axiomsClean stepCandidate121At
#axiomsClean stepCandidate121
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
