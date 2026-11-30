import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate13
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate13At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "candidate_vsoftmax") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vto_copy_4") :
    ∃ t, WriteStep (model rest) b (widthCandidate13 rows).surfaceBody "candidate_vto_copy_4" rows s t := by
  let next := runCandidate13 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate13 rest rows s b r0 fit capacity⟩,
    frameCandidate13 rest rows s⟩

theorem stepCandidate13 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate13.surfaceBody "candidate_vto_copy_4" 131072 s t := by
  rw [←widthCandidate13_exact]
  exact stepCandidate13At rest b 131072 s (fit "candidate_vsoftmax" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_4" 131072 (by decide))

#axiomsClean stepCandidate13At
#axiomsClean stepCandidate13
end
end VeriTile.Triton.FP.FA4MLA.Prefill
