import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate23
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate23At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
     (fit : rows ≤ 128) (capacity : rows ≤ b "candidate_vadd_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate23 rows).surfaceBody "candidate_vadd_3" rows s t := by
  let next := runCandidate23 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate23 rest rows s b  fit capacity⟩,
    frameCandidate23 rest rows s⟩

theorem stepCandidate23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate23.surfaceBody "candidate_vadd_3" 128 s t := by
  rw [←widthCandidate23_exact]
  exact stepCandidate23At rest b 128 s  (Nat.le_refl _) (fit "candidate_vadd_3" 128 (by decide))

#axiomsClean stepCandidate23At
#axiomsClean stepCandidate23
end
end VeriTile.Triton.FP.FA4MLA.Prefill
