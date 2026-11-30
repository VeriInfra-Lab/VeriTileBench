import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate28
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate28At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vsoftmax_1") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vto_copy_9") :
    ∃ t, WriteStep (model rest) b (widthCandidate28 rows).surfaceBody "candidate_vto_copy_9" rows s t := by
  let next := runCandidate28 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate28 rest rows s b r0 fit capacity⟩,
    frameCandidate28 rest rows s⟩

theorem stepCandidate28 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate28.surfaceBody "candidate_vto_copy_9" 2048 s t := by
  rw [←widthCandidate28_exact]
  exact stepCandidate28At rest b 2048 s (fit "candidate_vsoftmax_1" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_9" 2048 (by decide))

#axiomsClean stepCandidate28At
#axiomsClean stepCandidate28
end
end VeriTile.Triton.FP.FA4MLA.Decode
