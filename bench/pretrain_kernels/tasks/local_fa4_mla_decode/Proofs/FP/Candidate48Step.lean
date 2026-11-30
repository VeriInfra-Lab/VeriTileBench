import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate48
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate48At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "input2") (fit : rows ≤ 4096) (capacity : rows ≤ b "candidate_vto_copy_17") :
    ∃ t, WriteStep (model rest) b (widthCandidate48 rows).surfaceBody "candidate_vto_copy_17" rows s t := by
  let next := runCandidate48 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate48 rest rows s b r0 fit capacity⟩,
    frameCandidate48 rest rows s⟩

theorem stepCandidate48 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate48.surfaceBody "candidate_vto_copy_17" 4096 s t := by
  rw [←widthCandidate48_exact]
  exact stepCandidate48At rest b 4096 s (fit "input2" 16384 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_17" 4096 (by decide))

#axiomsClean stepCandidate48At
#axiomsClean stepCandidate48
end
end VeriTile.Triton.FP.FA4MLA.Decode
