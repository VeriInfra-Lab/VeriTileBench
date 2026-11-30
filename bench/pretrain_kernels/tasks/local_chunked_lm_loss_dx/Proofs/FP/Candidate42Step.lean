import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate42
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate42At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 6144 ≤ b "candidate_vmm_5") (fit : rows ≤ 20480) (capacity : rows ≤ b "candidate_vslice_scatter") :
    ∃ t, WriteStep (model rest) b (widthCandidate42 rows).surfaceBody "candidate_vslice_scatter" rows s t := by
  let next := runCandidate42 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate42 rest rows s b r0 fit capacity⟩,
    frameCandidate42 rest rows s⟩

theorem stepCandidate42 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate42.surfaceBody "candidate_vslice_scatter" 20480 s t := by
  rw [←widthCandidate42_exact]
  exact stepCandidate42At rest b 20480 s (fit "candidate_vmm_5" 6144 (by decide)) (Nat.le_refl _) (fit "candidate_vslice_scatter" 20480 (by decide))

#axiomsClean stepCandidate42At
#axiomsClean stepCandidate42
end
end VeriTile.Triton.FP.ChunkedLM.DX
