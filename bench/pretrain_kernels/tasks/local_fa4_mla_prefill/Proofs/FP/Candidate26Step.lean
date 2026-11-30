import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate26
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate26At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "candidate_vgt_1") (r1 : 131072 ≤ b "candidate_vmul_1") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vmasked_fill_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate26 rows).surfaceBody "candidate_vmasked_fill_1" rows s t := by
  let next := runCandidate26 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate26 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate26 rest rows s⟩

theorem stepCandidate26 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate26.surfaceBody "candidate_vmasked_fill_1" 131072 s t := by
  rw [←widthCandidate26_exact]
  exact stepCandidate26At rest b 131072 s (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_1" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vmasked_fill_1" 131072 (by decide))

#axiomsClean stepCandidate26At
#axiomsClean stepCandidate26
end
end VeriTile.Triton.FP.FA4MLA.Prefill
