import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate169
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate169At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "candidate_vto_copy_22") (fit : rows ≤ 65536) (capacity : rows ≤ b "out") :
    ∃ t, WriteStep (model rest) b (widthCandidate169 rows).surfaceBody "out" rows s t := by
  let next := runCandidate169 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate169 rest rows s b r0 fit capacity⟩,
    frameCandidate169 rest rows s⟩

theorem stepCandidate169 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate169.surfaceBody "out" 65536 s t := by
  rw [←widthCandidate169_exact]
  exact stepCandidate169At rest b 65536 s (fit "candidate_vto_copy_22" 65536 (by decide)) (Nat.le_refl _) (fit "out" 65536 (by decide))

#axiomsClean stepCandidate169At
#axiomsClean stepCandidate169
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
