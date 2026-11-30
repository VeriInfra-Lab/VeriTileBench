import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate76
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate76At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vadd_12") (r1 : 320 ≤ b "parameter1") (r2 : 96 ≤ b "candidate_vadd_11") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vscatter_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate76 rows).surfaceBody "candidate_vscatter_2" rows s t := by
  let next := runCandidate76 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate76 rest rows s b r0 r1 r2 fit capacity⟩,
    frameCandidate76 rest rows s⟩

theorem stepCandidate76 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate76.surfaceBody "candidate_vscatter_2" 98304 s t := by
  rw [←widthCandidate76_exact]
  exact stepCandidate76At rest b 98304 s (fit "candidate_vadd_12" 98304 (by decide)) (fit "parameter1" 320 (by decide)) (fit "candidate_vadd_11" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_2" 98304 (by decide))

#axiomsClean stepCandidate76At
#axiomsClean stepCandidate76
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
