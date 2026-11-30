import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate44
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate44At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "candidate_vmm_6") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vadd_9") :
    ∃ t, WriteStep (model rest) b (widthCandidate44 rows).surfaceBody "candidate_vadd_9" rows s t := by
  let next := runCandidate44 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate44 rest rows s b r0 fit capacity⟩,
    frameCandidate44 rest rows s⟩

theorem stepCandidate44 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate44.surfaceBody "candidate_vadd_9" 65536 s t := by
  rw [←widthCandidate44_exact]
  exact stepCandidate44At rest b 65536 s (fit "candidate_vmm_6" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_9" 65536 (by decide))

#axiomsClean stepCandidate44At
#axiomsClean stepCandidate44
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
