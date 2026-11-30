import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate126
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate126At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vsub_24") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vexp_10") :
    ∃ t, WriteStep (model rest) b (widthCandidate126 rows).surfaceBody "candidate_vexp_10" rows s t := by
  let next := runCandidate126 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate126 rest rows s b r0 fit capacity⟩,
    frameCandidate126 rest rows s⟩

theorem stepCandidate126 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate126.surfaceBody "candidate_vexp_10" 32768 s t := by
  rw [←widthCandidate126_exact]
  exact stepCandidate126At rest b 32768 s (fit "candidate_vsub_24" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vexp_10" 32768 (by decide))

#axiomsClean stepCandidate126At
#axiomsClean stepCandidate126
end
end VeriTile.Triton.FP.ChunkedLM.DX
