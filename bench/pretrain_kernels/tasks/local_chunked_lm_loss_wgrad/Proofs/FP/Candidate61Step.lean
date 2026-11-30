import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate61At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vmul_12") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmul_13") :
    ∃ t, WriteStep (model rest) b (widthCandidate61 rows).surfaceBody "candidate_vmul_13" rows s t := by
  let next := runCandidate61 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate61 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate61 rest rows s⟩

theorem stepCandidate61 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate61.surfaceBody "candidate_vmul_13" 96 s t := by
  rw [←widthCandidate61_exact]
  exact stepCandidate61At rest b 96 s (fit "candidate_vmul_12" 1 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_13" 96 (by decide))

#axiomsClean stepCandidate61At
#axiomsClean stepCandidate61
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
