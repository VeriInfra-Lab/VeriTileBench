import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate4
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate4At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "input3") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vto_copy_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate4 rows).surfaceBody "candidate_vto_copy_3" rows s t := by
  let next := runCandidate4 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate4 rest rows s b r0 fit capacity⟩,
    frameCandidate4 rest rows s⟩

theorem stepCandidate4 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate4.surfaceBody "candidate_vto_copy_3" 65536 s t := by
  rw [←widthCandidate4_exact]
  exact stepCandidate4At rest b 65536 s (fit "input3" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_3" 65536 (by decide))

#axiomsClean stepCandidate4At
#axiomsClean stepCandidate4
end
end VeriTile.Triton.FP.FA4MLA.Prefill
