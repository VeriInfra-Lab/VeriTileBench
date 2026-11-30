import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate3
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate3At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1048576 ≤ b "input2") (fit : rows ≤ 524288) (capacity : rows ≤ b "candidate_vto_copy_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate3 rows).surfaceBody "candidate_vto_copy_2" rows s t := by
  let next := runCandidate3 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate3 rest rows s b r0 fit capacity⟩,
    frameCandidate3 rest rows s⟩

theorem stepCandidate3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate3.surfaceBody "candidate_vto_copy_2" 524288 s t := by
  rw [←widthCandidate3_exact]
  exact stepCandidate3At rest b 524288 s (fit "input2" 1048576 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_2" 524288 (by decide))

#axiomsClean stepCandidate3At
#axiomsClean stepCandidate3
end
end VeriTile.Triton.FP.FA4MLA.Prefill
