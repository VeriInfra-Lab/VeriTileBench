import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate12
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate12At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "candidate_vmasked_fill") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vsoftmax") :
    ∃ t, WriteStep (model rest) b (widthCandidate12 rows).surfaceBody "candidate_vsoftmax" rows s t := by
  let next := runCandidate12 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate12 rest rows s b r0 fit capacity⟩,
    frameCandidate12 rest rows s⟩

theorem stepCandidate12 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate12.surfaceBody "candidate_vsoftmax" 131072 s t := by
  rw [←widthCandidate12_exact]
  exact stepCandidate12At rest b 131072 s (fit "candidate_vmasked_fill" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vsoftmax" 131072 (by decide))

#axiomsClean stepCandidate12At
#axiomsClean stepCandidate12
end
end VeriTile.Triton.FP.FA4MLA.Prefill
