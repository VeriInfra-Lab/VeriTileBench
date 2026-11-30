import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate56
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate56At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 256 ≤ b "candidate_vgt_3") (r1 : 2048 ≤ b "candidate_vmul_3") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vmasked_fill_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate56 rows).surfaceBody "candidate_vmasked_fill_3" rows s t := by
  let next := runCandidate56 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate56 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate56 rest rows s⟩

theorem stepCandidate56 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate56.surfaceBody "candidate_vmasked_fill_3" 2048 s t := by
  rw [←widthCandidate56_exact]
  exact stepCandidate56At rest b 2048 s (fit "candidate_vgt_3" 256 (by decide)) (fit "candidate_vmul_3" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vmasked_fill_3" 2048 (by decide))

#axiomsClean stepCandidate56At
#axiomsClean stepCandidate56
end
end VeriTile.Triton.FP.FA4MLA.Decode
