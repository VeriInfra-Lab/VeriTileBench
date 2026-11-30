import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate1
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate1At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "parameter2") (fit : rows ≤ 320) (capacity : rows ≤ b "candidate_vgt") :
    ∃ t, WriteStep (model rest) b (widthCandidate1 rows).surfaceBody "candidate_vgt" rows s t := by
  let next := runCandidate1 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate1 rest rows s b r0 fit capacity⟩,
    frameCandidate1 rest rows s⟩

theorem stepCandidate1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate1.surfaceBody "candidate_vgt" 320 s t := by
  rw [←widthCandidate1_exact]
  exact stepCandidate1At rest b 320 s (fit "parameter2" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgt" 320 (by decide))

#axiomsClean stepCandidate1At
#axiomsClean stepCandidate1
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
