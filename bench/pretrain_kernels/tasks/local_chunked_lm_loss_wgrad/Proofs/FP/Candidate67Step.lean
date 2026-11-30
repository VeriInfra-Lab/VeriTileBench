import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate67
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate67At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vdiv_1") (r1 : 98304 ≤ b "candidate_vexp_7") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vmul_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate67 rows).surfaceBody "candidate_vmul_14" rows s t := by
  let next := runCandidate67 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate67 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate67 rest rows s⟩

theorem stepCandidate67 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate67.surfaceBody "candidate_vmul_14" 98304 s t := by
  rw [←widthCandidate67_exact]
  exact stepCandidate67At rest b 98304 s (fit "candidate_vdiv_1" 96 (by decide)) (fit "candidate_vexp_7" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_14" 98304 (by decide))

#axiomsClean stepCandidate67At
#axiomsClean stepCandidate67
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
