import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate46
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate46At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "input1") (fit : rows ≤ 16384) (capacity : rows ≤ b "candidate_vto_copy_16") :
    ∃ t, WriteStep (model rest) b (widthCandidate46 rows).surfaceBody "candidate_vto_copy_16" rows s t := by
  let next := runCandidate46 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate46 rest rows s b r0 fit capacity⟩,
    frameCandidate46 rest rows s⟩

theorem stepCandidate46 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate46.surfaceBody "candidate_vto_copy_16" 16384 s t := by
  rw [←widthCandidate46_exact]
  exact stepCandidate46At rest b 16384 s (fit "input1" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_16" 16384 (by decide))

#axiomsClean stepCandidate46At
#axiomsClean stepCandidate46
end
end VeriTile.Triton.FP.FA4MLA.Decode
