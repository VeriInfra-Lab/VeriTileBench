import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate77
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate77At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter_2") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vadd_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate77 rows).surfaceBody "candidate_vadd_14" rows s t := by
  let next := runCandidate77 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate77 rest rows s b r0 fit capacity⟩,
    frameCandidate77 rest rows s⟩

theorem stepCandidate77 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate77.surfaceBody "candidate_vadd_14" 98304 s t := by
  rw [←widthCandidate77_exact]
  exact stepCandidate77At rest b 98304 s (fit "candidate_vscatter_2" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_14" 98304 (by decide))

#axiomsClean stepCandidate77At
#axiomsClean stepCandidate77
end
end VeriTile.Triton.FP.ChunkedLM.DX
