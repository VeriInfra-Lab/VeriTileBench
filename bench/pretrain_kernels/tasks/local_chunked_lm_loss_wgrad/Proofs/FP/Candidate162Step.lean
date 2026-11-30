import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate162
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate162At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vadd_26") (r1 : 32 ≤ b "candidate_vmax_8_index") (r2 : 32 ≤ b "candidate_vadd_25") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vscatter_7") :
    ∃ t, WriteStep (model rest) b (widthCandidate162 rows).surfaceBody "candidate_vscatter_7" rows s t := by
  let next := runCandidate162 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate162 rest rows s b r0 r1 r2 fit capacity⟩,
    frameCandidate162 rest rows s⟩

theorem stepCandidate162 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate162.surfaceBody "candidate_vscatter_7" 32768 s t := by
  rw [←widthCandidate162_exact]
  exact stepCandidate162At rest b 32768 s (fit "candidate_vadd_26" 32768 (by decide)) (fit "candidate_vmax_8_index" 32 (by decide)) (fit "candidate_vadd_25" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_7" 32768 (by decide))

#axiomsClean stepCandidate162At
#axiomsClean stepCandidate162
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
