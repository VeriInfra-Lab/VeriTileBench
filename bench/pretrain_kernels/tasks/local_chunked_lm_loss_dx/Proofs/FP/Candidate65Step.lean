import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate65
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate65At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vdiv_1") (r1 : 98304 ≤ b "candidate_vexp_7") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vmul_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate65 rows).surfaceBody "candidate_vmul_14" rows s t := by
  let next := runCandidate65 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate65 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate65 rest rows s⟩

theorem stepCandidate65 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate65.surfaceBody "candidate_vmul_14" 98304 s t := by
  rw [←widthCandidate65_exact]
  exact stepCandidate65At rest b 98304 s (fit "candidate_vdiv_1" 96 (by decide)) (fit "candidate_vexp_7" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_14" 98304 (by decide))

#axiomsClean stepCandidate65At
#axiomsClean stepCandidate65
end
end VeriTile.Triton.FP.ChunkedLM.DX
