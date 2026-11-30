import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate19
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate19At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 524288 ≤ b "input3") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vto_copy_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate19 rows).surfaceBody "candidate_vto_copy_8" rows s t := by
  let next := runCandidate19 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate19 rest rows s b r0 fit capacity⟩,
    frameCandidate19 rest rows s⟩

theorem stepCandidate19 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate19.surfaceBody "candidate_vto_copy_8" 131072 s t := by
  rw [←widthCandidate19_exact]
  exact stepCandidate19At rest b 131072 s (fit "input3" 524288 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_8" 131072 (by decide))

#axiomsClean stepCandidate19At
#axiomsClean stepCandidate19
end
end VeriTile.Triton.FP.FA4MLA.Decode
