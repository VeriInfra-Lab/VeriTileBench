import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate21
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate21At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "candidate_vbmm_2") (r1 : 131072 ≤ b "candidate_vbmm_3") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vadd_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate21 rows).surfaceBody "candidate_vadd_2" rows s t := by
  let next := runCandidate21 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate21 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate21 rest rows s⟩

theorem stepCandidate21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate21.surfaceBody "candidate_vadd_2" 131072 s t := by
  rw [←widthCandidate21_exact]
  exact stepCandidate21At rest b 131072 s (fit "candidate_vbmm_2" 131072 (by decide)) (fit "candidate_vbmm_3" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_2" 131072 (by decide))

#axiomsClean stepCandidate21At
#axiomsClean stepCandidate21
end
end VeriTile.Triton.FP.FA4MLA.Prefill
