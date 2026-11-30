import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate41
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate41At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 256 ≤ b "candidate_vgt_2") (r1 : 2048 ≤ b "candidate_vmul_2") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vmasked_fill_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate41 rows).surfaceBody "candidate_vmasked_fill_2" rows s t := by
  let next := runCandidate41 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate41 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate41 rest rows s⟩

theorem stepCandidate41 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate41.surfaceBody "candidate_vmasked_fill_2" 2048 s t := by
  rw [←widthCandidate41_exact]
  exact stepCandidate41At rest b 2048 s (fit "candidate_vgt_2" 256 (by decide)) (fit "candidate_vmul_2" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vmasked_fill_2" 2048 (by decide))

#axiomsClean stepCandidate41At
#axiomsClean stepCandidate41
end
end VeriTile.Triton.FP.FA4MLA.Decode
