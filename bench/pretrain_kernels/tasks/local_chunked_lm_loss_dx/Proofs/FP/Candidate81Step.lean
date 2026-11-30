import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate81
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate81At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 6144 ≤ b "candidate_vmm_8") (r1 : 20480 ≤ b "candidate_vslice_scatter") (fit : rows ≤ 20480) (capacity : rows ≤ b "candidate_vslice_scatter_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate81 rows).surfaceBody "candidate_vslice_scatter_1" rows s t := by
  let next := runCandidate81 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate81 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate81 rest rows s⟩

theorem stepCandidate81 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate81.surfaceBody "candidate_vslice_scatter_1" 20480 s t := by
  rw [←widthCandidate81_exact]
  exact stepCandidate81At rest b 20480 s (fit "candidate_vmm_8" 6144 (by decide)) (fit "candidate_vslice_scatter" 20480 (by decide)) (Nat.le_refl _) (fit "candidate_vslice_scatter_1" 20480 (by decide))

#axiomsClean stepCandidate81At
#axiomsClean stepCandidate81
end
end VeriTile.Triton.FP.ChunkedLM.DX
