import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate33
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate33At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "input2") (fit : rows ≤ 4096) (capacity : rows ≤ b "candidate_vto_copy_12") :
    ∃ t, WriteStep (model rest) b (widthCandidate33 rows).surfaceBody "candidate_vto_copy_12" rows s t := by
  let next := runCandidate33 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate33 rest rows s b r0 fit capacity⟩,
    frameCandidate33 rest rows s⟩

theorem stepCandidate33 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate33.surfaceBody "candidate_vto_copy_12" 4096 s t := by
  rw [←widthCandidate33_exact]
  exact stepCandidate33At rest b 4096 s (fit "input2" 16384 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_12" 4096 (by decide))

#axiomsClean stepCandidate33At
#axiomsClean stepCandidate33
end
end VeriTile.Triton.FP.FA4MLA.Decode
