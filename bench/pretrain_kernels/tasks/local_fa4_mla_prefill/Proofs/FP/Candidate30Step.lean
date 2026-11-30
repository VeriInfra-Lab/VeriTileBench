import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate30
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate30At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 524288 ≤ b "candidate_vmm") (r1 : 524288 ≤ b "candidate_vmm_1") (fit : rows ≤ 1048576) (capacity : rows ≤ b "candidate_vcat") :
    ∃ t, WriteStep (model rest) b (widthCandidate30 rows).surfaceBody "candidate_vcat" rows s t := by
  let next := runCandidate30 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate30 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate30 rest rows s⟩

theorem stepCandidate30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate30.surfaceBody "candidate_vcat" 1048576 s t := by
  rw [←widthCandidate30_exact]
  exact stepCandidate30At rest b 1048576 s (fit "candidate_vmm" 524288 (by decide)) (fit "candidate_vmm_1" 524288 (by decide)) (Nat.le_refl _) (fit "candidate_vcat" 1048576 (by decide))

#axiomsClean stepCandidate30At
#axiomsClean stepCandidate30
end
end VeriTile.Triton.FP.FA4MLA.Prefill
