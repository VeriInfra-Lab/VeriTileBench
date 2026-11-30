import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate108
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate108At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vdiv_2") (r1 : 98304 ≤ b "candidate_vexp_9") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vmul_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate108 rows).surfaceBody "candidate_vmul_19" rows s t := by
  let next := runCandidate108 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate108 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate108 rest rows s⟩

theorem stepCandidate108 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate108.surfaceBody "candidate_vmul_19" 98304 s t := by
  rw [←widthCandidate108_exact]
  exact stepCandidate108At rest b 98304 s (fit "candidate_vdiv_2" 96 (by decide)) (fit "candidate_vexp_9" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_19" 98304 (by decide))

#axiomsClean stepCandidate108At
#axiomsClean stepCandidate108
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
