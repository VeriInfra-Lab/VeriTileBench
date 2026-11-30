import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate51
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate51At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vbmm_6") (r1 : 2048 ≤ b "candidate_vbmm_7") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vadd_6") :
    ∃ t, WriteStep (model rest) b (widthCandidate51 rows).surfaceBody "candidate_vadd_6" rows s t := by
  let next := runCandidate51 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate51 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate51 rest rows s⟩

theorem stepCandidate51 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate51.surfaceBody "candidate_vadd_6" 2048 s t := by
  rw [←widthCandidate51_exact]
  exact stepCandidate51At rest b 2048 s (fit "candidate_vbmm_6" 2048 (by decide)) (fit "candidate_vbmm_7" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_6" 2048 (by decide))

#axiomsClean stepCandidate51At
#axiomsClean stepCandidate51
end
end VeriTile.Triton.FP.FA4MLA.Decode
