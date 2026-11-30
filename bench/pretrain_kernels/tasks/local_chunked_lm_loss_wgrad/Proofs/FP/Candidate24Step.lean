import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate24
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate24At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vsub_15") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vexp_5") :
    ∃ t, WriteStep (model rest) b (widthCandidate24 rows).surfaceBody "candidate_vexp_5" rows s t := by
  let next := runCandidate24 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate24 rest rows s b r0 fit capacity⟩,
    frameCandidate24 rest rows s⟩

theorem stepCandidate24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate24.surfaceBody "candidate_vexp_5" 98304 s t := by
  rw [←widthCandidate24_exact]
  exact stepCandidate24At rest b 98304 s (fit "candidate_vsub_15" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vexp_5" 98304 (by decide))

#axiomsClean stepCandidate24At
#axiomsClean stepCandidate24
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
