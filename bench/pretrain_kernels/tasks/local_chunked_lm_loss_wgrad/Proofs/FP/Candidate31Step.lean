import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate31
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate31At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_5") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vscatter_add") :
    ∃ t, WriteStep (model rest) b (widthCandidate31 rows).surfaceBody "candidate_vscatter_add" rows s t := by
  let next := runCandidate31 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate31 rest rows s b r0 fit capacity⟩,
    frameCandidate31 rest rows s⟩

theorem stepCandidate31 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate31.surfaceBody "candidate_vscatter_add" 96 s t := by
  rw [←widthCandidate31_exact]
  exact stepCandidate31At rest b 96 s (fit "candidate_vneg_5" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_add" 96 (by decide))

#axiomsClean stepCandidate31At
#axiomsClean stepCandidate31
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
