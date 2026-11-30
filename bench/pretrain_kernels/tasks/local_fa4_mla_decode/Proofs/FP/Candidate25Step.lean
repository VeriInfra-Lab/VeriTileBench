import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate25
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate25At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vsub_1") (fit : rows ≤ 256) (capacity : rows ≤ b "candidate_vgt_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate25 rows).surfaceBody "candidate_vgt_1" rows s t := by
  let next := runCandidate25 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate25 rest rows s b r0 fit capacity⟩,
    frameCandidate25 rest rows s⟩

theorem stepCandidate25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate25.surfaceBody "candidate_vgt_1" 256 s t := by
  rw [←widthCandidate25_exact]
  exact stepCandidate25At rest b 256 s (fit "candidate_vsub_1" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vgt_1" 256 (by decide))

#axiomsClean stepCandidate25At
#axiomsClean stepCandidate25
end
end VeriTile.Triton.FP.FA4MLA.Decode
