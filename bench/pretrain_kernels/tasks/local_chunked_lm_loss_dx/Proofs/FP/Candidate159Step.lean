import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate159
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate159At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vmm_14") (r1 : 20480 ≤ b "candidate_vslice_scatter_2") (fit : rows ≤ 20480) (capacity : rows ≤ b "candidate_vslice_scatter_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate159 rows).surfaceBody "candidate_vslice_scatter_3" rows s t := by
  let next := runCandidate159 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate159 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate159 rest rows s⟩

theorem stepCandidate159 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate159.surfaceBody "candidate_vslice_scatter_3" 20480 s t := by
  rw [←widthCandidate159_exact]
  exact stepCandidate159At rest b 20480 s (fit "candidate_vmm_14" 2048 (by decide)) (fit "candidate_vslice_scatter_2" 20480 (by decide)) (Nat.le_refl _) (fit "candidate_vslice_scatter_3" 20480 (by decide))

#axiomsClean stepCandidate159At
#axiomsClean stepCandidate159
end
end VeriTile.Triton.FP.ChunkedLM.DX
