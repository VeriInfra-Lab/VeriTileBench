import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate118
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate118At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter_5") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vto_copy_15") :
    ∃ t, WriteStep (model rest) b (widthCandidate118 rows).surfaceBody "candidate_vto_copy_15" rows s t := by
  let next := runCandidate118 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate118 rest rows s b r0 fit capacity⟩,
    frameCandidate118 rest rows s⟩

theorem stepCandidate118 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate118.surfaceBody "candidate_vto_copy_15" 98304 s t := by
  rw [←widthCandidate118_exact]
  exact stepCandidate118At rest b 98304 s (fit "candidate_vscatter_5" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_15" 98304 (by decide))

#axiomsClean stepCandidate118At
#axiomsClean stepCandidate118
end
end VeriTile.Triton.FP.ChunkedLM.DX
