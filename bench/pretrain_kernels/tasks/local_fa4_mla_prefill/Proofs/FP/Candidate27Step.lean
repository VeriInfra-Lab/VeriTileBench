import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate27
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate27At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "candidate_vmasked_fill_1") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vsoftmax_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate27 rows).surfaceBody "candidate_vsoftmax_1" rows s t := by
  let next := runCandidate27 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate27 rest rows s b r0 fit capacity⟩,
    frameCandidate27 rest rows s⟩

theorem stepCandidate27 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate27.surfaceBody "candidate_vsoftmax_1" 131072 s t := by
  rw [←widthCandidate27_exact]
  exact stepCandidate27At rest b 131072 s (fit "candidate_vmasked_fill_1" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vsoftmax_1" 131072 (by decide))

#axiomsClean stepCandidate27At
#axiomsClean stepCandidate27
end
end VeriTile.Triton.FP.FA4MLA.Prefill
