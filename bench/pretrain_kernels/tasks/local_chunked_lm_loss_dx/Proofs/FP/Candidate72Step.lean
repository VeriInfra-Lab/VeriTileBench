import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate72
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate72At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vscatter_add_1") (r1 : 96 ≤ b "candidate_vgather_8") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate72 rows).surfaceBody "candidate_vadd_11" rows s t := by
  let next := runCandidate72 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate72 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate72 rest rows s⟩

theorem stepCandidate72 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate72.surfaceBody "candidate_vadd_11" 96 s t := by
  rw [←widthCandidate72_exact]
  exact stepCandidate72At rest b 96 s (fit "candidate_vscatter_add_1" 96 (by decide)) (fit "candidate_vgather_8" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_11" 96 (by decide))

#axiomsClean stepCandidate72At
#axiomsClean stepCandidate72
end
end VeriTile.Triton.FP.ChunkedLM.DX
