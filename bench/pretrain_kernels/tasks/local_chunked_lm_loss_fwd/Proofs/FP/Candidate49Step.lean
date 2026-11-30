import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate49
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate49At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vmm_3") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vto_copy_4") :
    ∃ t, WriteStep (model rest) b (widthCandidate49 rows).surfaceBody "candidate_vto_copy_4" rows s t := by
  let next := runCandidate49 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate49 rest rows s b r0 fit capacity⟩,
    frameCandidate49 rest rows s⟩

theorem stepCandidate49 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate49.surfaceBody "candidate_vto_copy_4" 32768 s t := by
  rw [←widthCandidate49_exact]
  exact stepCandidate49At rest b 32768 s (fit "candidate_vmm_3" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_4" 32768 (by decide))

#axiomsClean stepCandidate49At
#axiomsClean stepCandidate49
end
end VeriTile.Triton.FP.ChunkedLM
