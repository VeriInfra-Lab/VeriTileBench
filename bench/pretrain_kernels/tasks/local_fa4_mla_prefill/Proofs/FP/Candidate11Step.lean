import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate11
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate11At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 16384 ≤ b "candidate_vgt") (r1 : 131072 ≤ b "candidate_vmul") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vmasked_fill") :
    ∃ t, WriteStep (model rest) b (widthCandidate11 rows).surfaceBody "candidate_vmasked_fill" rows s t := by
  let next := runCandidate11 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate11 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate11 rest rows s⟩

theorem stepCandidate11 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate11.surfaceBody "candidate_vmasked_fill" 131072 s t := by
  rw [←widthCandidate11_exact]
  exact stepCandidate11At rest b 131072 s (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vmasked_fill" 131072 (by decide))

#axiomsClean stepCandidate11At
#axiomsClean stepCandidate11
end
end VeriTile.Triton.FP.FA4MLA.Prefill
