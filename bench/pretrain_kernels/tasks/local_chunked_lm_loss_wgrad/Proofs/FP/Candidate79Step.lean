import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate79
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate79At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter_2") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vadd_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate79 rows).surfaceBody "candidate_vadd_14" rows s t := by
  let next := runCandidate79 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate79 rest rows s b r0 fit capacity⟩,
    frameCandidate79 rest rows s⟩

theorem stepCandidate79 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate79.surfaceBody "candidate_vadd_14" 98304 s t := by
  rw [←widthCandidate79_exact]
  exact stepCandidate79At rest b 98304 s (fit "candidate_vscatter_2" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_14" 98304 (by decide))

#axiomsClean stepCandidate79At
#axiomsClean stepCandidate79
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
