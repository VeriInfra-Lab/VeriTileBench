import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate83
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate83At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vmm_10") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vto_copy_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate83 rows).surfaceBody "candidate_vto_copy_14" rows s t := by
  let next := runCandidate83 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate83 rest rows s b r0 fit capacity⟩,
    frameCandidate83 rest rows s⟩

theorem stepCandidate83 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate83.surfaceBody "candidate_vto_copy_14" 98304 s t := by
  rw [←widthCandidate83_exact]
  exact stepCandidate83At rest b 98304 s (fit "candidate_vmm_10" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_14" 98304 (by decide))

#axiomsClean stepCandidate83At
#axiomsClean stepCandidate83
end
end VeriTile.Triton.FP.ChunkedLM.DX
