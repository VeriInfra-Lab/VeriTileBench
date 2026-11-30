import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate55
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate55At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vsub_3") (fit : rows ≤ 256) (capacity : rows ≤ b "candidate_vgt_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate55 rows).surfaceBody "candidate_vgt_3" rows s t := by
  let next := runCandidate55 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate55 rest rows s b r0 fit capacity⟩,
    frameCandidate55 rest rows s⟩

theorem stepCandidate55 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate55.surfaceBody "candidate_vgt_3" 256 s t := by
  rw [←widthCandidate55_exact]
  exact stepCandidate55At rest b 256 s (fit "candidate_vsub_3" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vgt_3" 256 (by decide))

#axiomsClean stepCandidate55At
#axiomsClean stepCandidate55
end
end VeriTile.Triton.FP.FA4MLA.Decode
