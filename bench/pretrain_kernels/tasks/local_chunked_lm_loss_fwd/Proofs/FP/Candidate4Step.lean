import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate4
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate4At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vmm") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vto_copy_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate4 rows).surfaceBody "candidate_vto_copy_1" rows s t := by
  let next := runCandidate4 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate4 rest rows s b r0 fit capacity⟩,
    frameCandidate4 rest rows s⟩

theorem stepCandidate4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate4.surfaceBody "candidate_vto_copy_1" 98304 s t := by
  rw [←widthCandidate4_exact]
  exact stepCandidate4At rest b 98304 s (fit "candidate_vmm" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_1" 98304 (by decide))

#axiomsClean stepCandidate4At
#axiomsClean stepCandidate4
end
end VeriTile.Triton.FP.ChunkedLM
