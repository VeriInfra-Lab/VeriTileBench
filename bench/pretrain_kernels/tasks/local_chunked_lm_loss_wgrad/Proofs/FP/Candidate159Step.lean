import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate159
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate159At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vscatter_6") (r1 : 32 ≤ b "candidate_vmax_8_index") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vgather_15") :
    ∃ t, WriteStep (model rest) b (widthCandidate159 rows).surfaceBody "candidate_vgather_15" rows s t := by
  let next := runCandidate159 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate159 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate159 rest rows s⟩

theorem stepCandidate159 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate159.surfaceBody "candidate_vgather_15" 32 s t := by
  rw [←widthCandidate159_exact]
  exact stepCandidate159At rest b 32 s (fit "candidate_vscatter_6" 32768 (by decide)) (fit "candidate_vmax_8_index" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_15" 32 (by decide))

#axiomsClean stepCandidate159At
#axiomsClean stepCandidate159
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
