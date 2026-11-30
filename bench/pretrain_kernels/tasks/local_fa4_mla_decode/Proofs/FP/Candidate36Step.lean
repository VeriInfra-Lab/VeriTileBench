import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate36
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate36At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vbmm_4") (r1 : 2048 ≤ b "candidate_vbmm_5") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vadd_4") :
    ∃ t, WriteStep (model rest) b (widthCandidate36 rows).surfaceBody "candidate_vadd_4" rows s t := by
  let next := runCandidate36 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate36 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate36 rest rows s⟩

theorem stepCandidate36 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate36.surfaceBody "candidate_vadd_4" 2048 s t := by
  rw [←widthCandidate36_exact]
  exact stepCandidate36At rest b 2048 s (fit "candidate_vbmm_4" 2048 (by decide)) (fit "candidate_vbmm_5" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_4" 2048 (by decide))

#axiomsClean stepCandidate36At
#axiomsClean stepCandidate36
end
end VeriTile.Triton.FP.FA4MLA.Decode
